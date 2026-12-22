#!/usr/bin/env bash
# scripts/verify-local.sh — 100% LOCAL, fail-closed verification pipeline for JaquayScript.
#
# There is no hosted CI for this repository. This script is the single source of truth for
# "is the tree green?". Every stage either passes, or the script exits non-zero.
#
# Stages:
#   1. rust      cargo test --offline --workspace + clippy (-D warnings, excl. jaquay-kernel) (+ build `jaquay`)
#   2. examples  `jaquay check` on every examples/**/*.jaq:
#                  *bug*.jaq  MUST fail with exit 1 and `OVERALL VERDICT: [FAIL]` (+ counterexample)
#                  others     MUST pass with exit 0 and `OVERALL VERDICT: [PASS]`
#   3. lean      lake -d proofs/metatheory build, 0 `sorry`, no extra axioms, no native_decide,
#                and `#print axioms` audit (Audit.lean, if present) uses only
#                propext / Quot.sound / Classical.choice
#   4. lean-oracle  executable Lean 4 reference differential oracle (`jaquay-lean-oracle` vs.
#                `jaquay-checker`: CTL 12-op + ROBBD, WF/SF lassos + GBA, zones, symmetry hLift,
#                POR/slice, kernel BV, exact rational DTMC, and mutation falsification probes)
#   5. anneal    official google/anneal (cargo-anneal 0.2.0-alpha.18) against
#                anneal-request.json (+ proofs/jaquay-kernel/requests/*.json), Receipt v3 checked:
#                schema_version == 3, verified status, empty taint list.
#
# Anneal backends (official Anneal requires a Linux kernel for /proc/self/maps driver auth):
#   native  `cargo anneal` works on this host (x86_64 Linux).
#   lima    macOS arm64: Lima `vz` VM (Ubuntu 24.04 arm64, zero Rosetta, zero Docker) running
#           official `google/anneal` compiled natively for `aarch64-unknown-linux-gnu` with
#           `x86_64-unknown-linux-gnu` `rust-std` and pinned `lean-4.35.0-linux_aarch64`.
#           Verification inputs are streamed in over stdin; untainted Receipt v3 comes back over stdout.
#
# Usage:
#   scripts/verify-local.sh                 # all stages; Anneal auto-detected (SKIPPED loudly if absent)
#   scripts/verify-local.sh --with-anneal   # Anneal REQUIRED (fail if no backend is available)
#   scripts/verify-local.sh --no-anneal     # skip Anneal explicitly
#   scripts/verify-local.sh --setup-anneal  # provision the Lima backend (NEEDS NETWORK, ~2.5 GB), then verify
#   scripts/verify-local.sh --only anneal   # run a single stage (rust|examples|lean|lean-oracle|anneal)
#
# Environment overrides:
#   ANNEAL_BACKEND=auto|native|lima   (default auto)
#   JAQUAY_ANNEAL_VM=jaquay-anneal    Lima instance name
#   CARGO_NET_OFFLINE is forced to true for the Rust stage.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

# ---------------------------------------------------------------------------------------------
# Pins
# ---------------------------------------------------------------------------------------------
ANNEAL_VERSION="0.2.0-alpha.18"
ANNEAL_TAG="anneal-v0.2.0-alpha.18"
ANNEAL_RUST_DATE="2026-05-31"
ANNEAL_LEAN_VER="4.35.0"
ANNEAL_LEAN_ARM64_SHA256="c8f0f8a3920e839718b1343e6781fd80a3e9b1024fbcd7078eb30f54e806b028"
ANNEAL_LEAN_ARM64_URL="https://github.com/leanprover/lean4/releases/download/v${ANNEAL_LEAN_VER}/lean-${ANNEAL_LEAN_VER}-linux_aarch64.tar.zst"
UBUNTU_RELEASE_DIR="https://cloud-images.ubuntu.com/releases/noble/release-20261017"
UBUNTU_IMG="ubuntu-24.04-server-cloudimg-arm64.img"
VM="${JAQUAY_ANNEAL_VM:-jaquay-anneal}"
BUNDLE="/opt/jaquay-anneal/bundle"
ANNEAL_BIN="/opt/jaquay-anneal/bin/cargo-anneal"
CACHE="${CARGO_TARGET_DIR:-$ROOT/target}/anneal-local" # gitignored (respects CARGO_TARGET_DIR)
RECEIPT_DIR="$ROOT/proofs/jaquay-kernel/artifacts"   # gitignored (/proofs/**/artifacts)

# ---------------------------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------------------------
ANNEAL_MODE="auto"     # auto | require | skip
SETUP_ANNEAL=0
ONLY=""
BACKEND="${ANNEAL_BACKEND:-auto}"

usage() { sed -n '2,40p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; }

while [[ $# -gt 0 ]]; do
  case "$1" in
    --with-anneal) ANNEAL_MODE="require" ;;
    --no-anneal) ANNEAL_MODE="skip" ;;
    --setup-anneal) SETUP_ANNEAL=1; ANNEAL_MODE="require" ;;
    --backend) shift; BACKEND="${1:?--backend needs a value}" ;;
    --only) shift; ONLY="${1:?--only needs a stage}" ;;
    -h|--help) usage; exit 0 ;;
    *) echo "error: unknown argument '$1' (see --help)" >&2; exit 2 ;;
  esac
  shift
done

case "$ONLY" in ""|rust|examples|lean|lean-oracle|anneal) ;; *) echo "error: unknown stage '$ONLY'" >&2; exit 2 ;; esac
case "$BACKEND" in auto|native|lima) ;; *) echo "error: unknown backend '$BACKEND'" >&2; exit 2 ;; esac

# ---------------------------------------------------------------------------------------------
# Reporting helpers
# ---------------------------------------------------------------------------------------------
declare -a SUMMARY=()
FAILED=0
bold() { printf '\033[1m%s\033[0m\n' "$*"; }
stage() { echo; bold "==> [$1] $2"; }
pass() { SUMMARY+=("PASS     $1"); echo "    PASS: $1"; }
fail() { SUMMARY+=("FAIL     $1"); echo "    FAIL: $1" >&2; FAILED=1; }
skip() { SUMMARY+=("SKIPPED  $1"); echo "    SKIPPED: $1" >&2; }
want() { [[ -z "$ONLY" || "$ONLY" == "$1" ]]; }

finish() {
  echo
  bold "==================== verify-local summary ===================="
  for line in ${SUMMARY[@]+"${SUMMARY[@]}"}; do echo "  $line"; done
  if [[ $FAILED -ne 0 ]]; then
    bold "RESULT: FAIL"
    exit 1
  fi
  local skipped=0 line
  for line in ${SUMMARY[@]+"${SUMMARY[@]}"}; do [[ "$line" == SKIPPED* ]] && skipped=$((skipped + 1)); done
  if [[ $skipped -gt 0 ]]; then
    bold "RESULT: PASS with $skipped SKIPPED check(s) — NOT a full verification (use --with-anneal)"
  else
    bold "RESULT: PASS"
  fi
  exit 0
}

# ---------------------------------------------------------------------------------------------
# Stage 1: Rust (offline)
# ---------------------------------------------------------------------------------------------
JAQUAY_BIN="${CARGO_TARGET_DIR:-$ROOT/target}/debug/jaquay"
rust_built=0

stage_rust() {
  stage rust "cargo test --offline --workspace + clippy (-D warnings)"
  if CARGO_NET_OFFLINE=true cargo test --offline --workspace; then
    pass "cargo test --offline --workspace"
  else
    fail "cargo test --offline --workspace"
  fi
  if CARGO_NET_OFFLINE=true cargo clippy --offline --workspace --all-targets --exclude jaquay-kernel --no-deps -- -D warnings; then
    pass "cargo clippy --offline --workspace --all-targets --exclude jaquay-kernel -- -D warnings"
  else
    fail "cargo clippy --offline --workspace --all-targets --exclude jaquay-kernel -- -D warnings"
  fi
}

build_cli() {
  [[ $rust_built -eq 1 ]] && return 0
  if CARGO_NET_OFFLINE=true cargo build --offline --bin jaquay; then
    rust_built=1
    return 0
  fi
  return 1
}

# ---------------------------------------------------------------------------------------------
# Stage 2: jaquay check on examples
# ---------------------------------------------------------------------------------------------
stage_examples() {
  stage examples "jaquay check on examples/**/*.jaq"
  if ! build_cli; then
    fail "cargo build --offline --bin jaquay"
    return
  fi
  local found=0 f out rc
  while IFS= read -r f; do
    found=1
    set +e
    out="$("$JAQUAY_BIN" check "$f" 2>&1)"
    rc=$?
    set -e
    case "$(basename "$f")" in
      *bug*)
        if [[ $rc -eq 1 ]] && grep -q 'OVERALL VERDICT: \[FAIL\]' <<<"$out" \
           && grep -qi 'counterexample' <<<"$out"; then
          pass "jaquay check $f -> expected FAIL caught (exit 1, counterexample emitted)"
        else
          echo "$out" | tail -40
          fail "jaquay check $f -> expected a [FAIL] verdict with a counterexample, got exit $rc"
        fi
        ;;
      *)
        if [[ $rc -eq 0 ]] && grep -q 'OVERALL VERDICT: \[PASS\]' <<<"$out"; then
          pass "jaquay check $f -> PASS"
        else
          echo "$out" | tail -40
          fail "jaquay check $f -> expected [PASS], got exit $rc"
        fi
        ;;
    esac
  done < <(find examples -name '*.jaq' -not -name '._*' | LC_ALL=C sort)
  [[ $found -eq 1 ]] || fail "no examples/**/*.jaq found"
}

# ---------------------------------------------------------------------------------------------
# Stage 3: Lean 4 metatheory
# ---------------------------------------------------------------------------------------------
# Strips Lean comments (nested /- -/ and --) and string literals, then reports forbidden tokens.
lean_source_scan() {
  python3 - "$@" <<'PY'
import re, sys, pathlib
bad = []
pat = re.compile(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(private\s+|protected\s+)?(axiom|unsafe\s+axiom)\b|\bimplemented_by\b|\bdecide\s*:=\s*by\s+native', re.M)
def strip(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)
for root in sys.argv[1:]:
    for p in sorted(pathlib.Path(root).rglob('*.lean')):
        if '.lake' in p.parts or p.name.startswith('._'):
            continue
        text = strip(p.read_text(encoding='utf-8'))
        for m in pat.finditer(text):
            line = text.count('\n', 0, m.start()) + 1
            bad.append(f"{p}:{line}: forbidden token `{m.group(0).strip()}`")
for b in bad:
    print(b)
sys.exit(1 if bad else 0)
PY
}

stage_lean() {
  stage lean "lake -d proofs/metatheory build (0 sorry, standard axioms only)"
  if ! command -v lake >/dev/null 2>&1; then
    fail "lake not found on PATH (install elan / Lean 4.36.0)"
    return
  fi
  local log="$CACHE/lake-build.log"
  mkdir -p "$CACHE"
  set +e
  lake -d proofs/metatheory build 2>&1 | tee "$log"
  local rc=${PIPESTATUS[0]}
  set -e
  if [[ $rc -ne 0 ]]; then
    fail "lake -d proofs/metatheory build (exit $rc)"
  elif grep -Eq "declaration uses 'sorry'|sorryAx" "$log"; then
    fail "lake build log mentions sorry/sorryAx"
  else
    pass "lake -d proofs/metatheory build"
  fi

  if lean_source_scan proofs/metatheory proofs/jaquay-kernel; then
    pass "Lean source scan: 0 sorry/admit/axiom/native_decide in proofs/"
  else
    fail "Lean source scan found forbidden tokens (see above)"
  fi

  local audit="proofs/metatheory/JaquayMetatheory/Audit.lean"
  if [[ -f "$audit" ]]; then
    local alog="$CACHE/lean-audit.log"
    set +e
    lake -d proofs/metatheory env lean "$ROOT/$audit" >"$alog" 2>&1
    rc=$?
    set -e
    cat "$alog"
    if [[ $rc -ne 0 ]]; then
      fail "lean $audit (exit $rc)"
    elif ! python3 - "$alog" <<'PY'
import re, sys
allowed = {"propext", "Quot.sound", "Classical.choice"}
text = open(sys.argv[1], encoding="utf-8").read()
# Lean prints either "'T' depends on axioms: [a, b]" or "'T' does not depend on any axioms".
deps = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S)
clean = re.findall(r"'([^']+)' does not depend on any axioms", text)
if not deps and not clean:
    print("audit: no `#print axioms` output found"); sys.exit(1)
bad = False
for thm, axs in deps:
    extra = {a.strip() for a in axs.replace("\n", " ").split(",") if a.strip()} - allowed
    if extra:
        print(f"audit: {thm} uses non-standard axioms {sorted(extra)}"); bad = True
print(f"audit: {len(deps) + len(clean)} theorems audited, non-standard axioms: {'YES' if bad else 'none'}")
sys.exit(1 if bad else 0)
PY
    then
      fail "#print axioms audit ($audit)"
    else
      pass "#print axioms audit: only propext / Quot.sound / Classical.choice"
    fi
  fi
}

# ---------------------------------------------------------------------------------------------
# Stage 4: Executable Lean 4 reference differential oracle
# ---------------------------------------------------------------------------------------------
stage_lean_oracle() {
  stage lean-oracle "jaquay-lean-oracle differential & mutation suite (fail-closed)"
  if ! command -v lake >/dev/null 2>&1; then
    fail "lake not found on PATH (required for lean-oracle)"
    return
  fi
  if ! lake -d proofs/metatheory build jaquay-lean-oracle; then
    fail "lake -d proofs/metatheory build jaquay-lean-oracle"
    return
  fi
  if CARGO_NET_OFFLINE=true JAQUAY_REQUIRE_LEAN_ORACLE=1 \
     cargo test --offline -p jaquay-checker --test lean_reference_oracle; then
    pass "JAQUAY_REQUIRE_LEAN_ORACLE=1 cargo test -p jaquay-checker --test lean_reference_oracle"
  else
    fail "JAQUAY_REQUIRE_LEAN_ORACLE=1 cargo test -p jaquay-checker --test lean_reference_oracle"
  fi
  if CARGO_NET_OFFLINE=true JAQUAY_REQUIRE_LEAN_ORACLE=1 \
     cargo test --offline -p jaquay-checker --test certificate_checker; then
    pass "JAQUAY_REQUIRE_LEAN_ORACLE=1 cargo test -p jaquay-checker --test certificate_checker"
  else
    fail "JAQUAY_REQUIRE_LEAN_ORACLE=1 cargo test -p jaquay-checker --test certificate_checker"
  fi
}

# ---------------------------------------------------------------------------------------------
# Stage 5: official google/anneal
# ---------------------------------------------------------------------------------------------
native_available() {
  command -v cargo >/dev/null 2>&1 && cargo anneal --version >/dev/null 2>&1
}

lima_status() {
  command -v limactl >/dev/null 2>&1 || { echo "absent"; return; }
  local st
  st="$(limactl list --format '{{.Status}}' "$VM" 2>/dev/null || true)"
  echo "${st:-absent}"
}

guest() { limactl shell --workdir / "$VM" "$@"; }

lima_ready() {
  [[ "$(lima_status)" == "Running" ]] || return 1
  guest test -x "$ANNEAL_BIN" -a -x "$BUNDLE/bin/anneal-rustc-capture" -a -x "$BUNDLE/lean/bin/lean" >/dev/null 2>&1
}

sha256_of() { shasum -a 256 "$1" | awk '{print $1}'; }

# Downloads use host curl, which honors CURL_CA_BUNDLE / SSL_CERT_FILE / HTTPS_PROXY.
fetch() {
  local url="$1" out="$2"
  [[ -s "$out" ]] && return 0
  echo "    downloading $url"
  curl -fSL --retry 3 -o "$out.part" "$url"
  mv "$out.part" "$out"
}

setup_lima() {
  stage anneal-setup "Provisioning native arm64-linux official google/anneal ($ANNEAL_TAG) inside Lima vz VM '$VM' (no Rosetta, no Docker)"
  [[ "$(uname -s)" == "Darwin" ]] || { echo "Lima backend is for macOS hosts" >&2; return 1; }
  command -v limactl >/dev/null || { echo "limactl not found (brew install lima)" >&2; return 1; }
  mkdir -p "$CACHE/dl"

  # 1. Ensure Lima arm64 Ubuntu 24.04 VM is running (boot from host-fetched image if absent).
  local st
  st="$(lima_status)"
  if [[ "$st" != "Running" ]]; then
    if [[ "$st" != "absent" ]]; then
      if ! limactl start --tty=false "$VM"; then
        limactl delete --force "$VM"
        st="absent"
      fi
    fi
  fi
  if [[ "$(lima_status)" == "absent" ]]; then
    fetch "$UBUNTU_RELEASE_DIR/SHA256SUMS" "$CACHE/ubuntu-SHA256SUMS"
    fetch "$UBUNTU_RELEASE_DIR/$UBUNTU_IMG" "$CACHE/$UBUNTU_IMG"
    local want_img
    want_img="$(awk -v f="*$UBUNTU_IMG" '$2==f {print $1}' "$CACHE/ubuntu-SHA256SUMS")"
    [[ -n "$want_img" && "$(sha256_of "$CACHE/$UBUNTU_IMG")" == "$want_img" ]] \
      || { echo "checksum mismatch for $UBUNTU_IMG" >&2; rm -f "$CACHE/$UBUNTU_IMG"; return 1; }
    limactl start --name="$VM" --vm-type=vz --containerd=none --mount-none \
      --cpus=8 --memory=16 --disk=80 --tty=false \
      --set ".images = [{\"location\": \"$CACHE/$UBUNTU_IMG\", \"arch\": \"aarch64\"}]" \
      template:ubuntu-24.04
  fi
  [[ "$(lima_status)" == "Running" ]] || { echo "Lima VM '$VM' failed to start" >&2; return 1; }

  # 2. Host-download pinned google/anneal source, Lean 4.35.0 linux_aarch64, and Rust nightly-2026-05-31.
  local anneal_src="$ROOT/target/anneal-native/anneal"
  if [[ ! -d "$anneal_src/.git" ]]; then
    mkdir -p "$(dirname "$anneal_src")"
    git clone --depth 1 --branch "$ANNEAL_TAG" https://github.com/google/anneal.git "$anneal_src"
  fi

  local lean_tar="$CACHE/dl/lean-${ANNEAL_LEAN_VER}-linux_aarch64.tar.zst"
  fetch "$ANNEAL_LEAN_ARM64_URL" "$lean_tar"
  local got_lean
  got_lean="$(sha256_of "$lean_tar")"
  [[ "$got_lean" == "$ANNEAL_LEAN_ARM64_SHA256" ]] \
    || { echo "Lean arm64 SHA-256 mismatch: got $got_lean, want $ANNEAL_LEAN_ARM64_SHA256" >&2; rm -f "$lean_tar"; return 1; }
  echo "    Lean $ANNEAL_LEAN_VER linux_aarch64 SHA-256 OK ($got_lean)"

  for comp in cargo rustc rust-std rustc-dev llvm-tools; do
    fetch "https://static.rust-lang.org/dist/${ANNEAL_RUST_DATE}/${comp}-nightly-aarch64-unknown-linux-gnu.tar.gz" \
      "$CACHE/dl/${comp}-nightly-aarch64-unknown-linux-gnu.tar.gz"
  done
  local std_x64="$CACHE/dl/rust-std-nightly-x86_64-unknown-linux-gnu.tar.gz"
  if [[ ! -s "$std_x64" && -s "$ROOT/target/anneal-native/downloads/rust-std-nightly-x86_64-unknown-linux-gnu.tar.gz" ]]; then
    cp "$ROOT/target/anneal-native/downloads/rust-std-nightly-x86_64-unknown-linux-gnu.tar.gz" "$std_x64"
  fi
  fetch "https://static.rust-lang.org/dist/${ANNEAL_RUST_DATE}/rust-std-nightly-x86_64-unknown-linux-gnu.tar.gz" "$std_x64"

  # 3. Proxy pass-through for guest apt/cargo fetch during provisioning only.
  local proxy="${HTTPS_PROXY:-${https_proxy:-}}"
  proxy="${proxy/127.0.0.1/192.168.5.2}"
  proxy="${proxy/localhost/192.168.5.2}"
  local ca="${SSL_CERT_FILE:-${CURL_CA_BUNDLE:-}}"
  if [[ -n "$ca" && -f "$ca" ]]; then
    guest sudo bash -c "mkdir -p /usr/local/share/ca-certificates && cat > /usr/local/share/ca-certificates/host-proxy.crt && update-ca-certificates >/dev/null" < "$ca"
  fi

  # 4. Install build prerequisites + bubblewrap in native arm64 guest.
  guest sudo env DEBIAN_FRONTEND=noninteractive \
    ${proxy:+http_proxy="$proxy" https_proxy="$proxy" HTTP_PROXY="$proxy" HTTPS_PROXY="$proxy"} \
    bash -euo pipefail -c '
      apt-get update -qq
      apt-get install -y -qq --no-install-recommends ca-certificates build-essential pkg-config \
        libssl-dev zlib1g-dev zstd xz-utils jq python3 bubblewrap patchelf >/dev/null
    '

  # 5. Stream Anneal source & verified toolchains into /opt/jaquay-anneal inside guest.
  if ! guest test -x /opt/jaquay-anneal/lean/bin/lean; then
    guest sudo bash -euo pipefail -c '
      rm -rf /opt/jaquay-anneal/lean.tmp && mkdir -p /opt/jaquay-anneal/lean.tmp
      tar --zstd --strip-components=1 -xf - -C /opt/jaquay-anneal/lean.tmp
      mv /opt/jaquay-anneal/lean.tmp /opt/jaquay-anneal/lean
    ' < "$lean_tar"
  fi

  if ! guest test -x /opt/jaquay-anneal/rust/bin/rustc; then
    guest sudo bash -euo pipefail -c 'rm -rf /opt/jaquay-anneal/rust.tmp /opt/jaquay-anneal/tmp_ext && mkdir -p /opt/jaquay-anneal/rust.tmp /opt/jaquay-anneal/tmp_ext'
    for tarfile in \
      "$CACHE/dl/cargo-nightly-aarch64-unknown-linux-gnu.tar.gz" \
      "$CACHE/dl/rustc-nightly-aarch64-unknown-linux-gnu.tar.gz" \
      "$CACHE/dl/rust-std-nightly-aarch64-unknown-linux-gnu.tar.gz" \
      "$CACHE/dl/rustc-dev-nightly-aarch64-unknown-linux-gnu.tar.gz" \
      "$CACHE/dl/llvm-tools-nightly-aarch64-unknown-linux-gnu.tar.gz" \
      "$std_x64"; do
      guest sudo bash -euo pipefail -c '
        rm -rf /opt/jaquay-anneal/tmp_ext && mkdir -p /opt/jaquay-anneal/tmp_ext
        tar -xzf - -C /opt/jaquay-anneal/tmp_ext
        top="$(ls /opt/jaquay-anneal/tmp_ext | sed -n 1p)"
        comp="$(find "/opt/jaquay-anneal/tmp_ext/$top" -mindepth 1 -maxdepth 1 -type d | sed -n 1p)"
        cp -a "$comp"/* /opt/jaquay-anneal/rust.tmp/
        rm -rf /opt/jaquay-anneal/tmp_ext
      ' < "$tarfile"
    done
    guest sudo mv /opt/jaquay-anneal/rust.tmp /opt/jaquay-anneal/rust
  fi

  if ! guest test -f /opt/jaquay-anneal/src/Cargo.toml; then
    COPYFILE_DISABLE=1 tar -C "$anneal_src" --exclude ./target --exclude ./.git --exclude '._*' -cf - . \
      | guest sudo bash -euo pipefail -c 'rm -rf /opt/jaquay-anneal/src && mkdir -p /opt/jaquay-anneal/src && tar -xf - -C /opt/jaquay-anneal/src'
  fi

  # 6. Build anneal-rustc-capture + cargo-anneal natively for aarch64-unknown-linux-gnu and stage prebuilt bundle.
  guest sudo env HOME=/root \
    ${proxy:+http_proxy="$proxy" https_proxy="$proxy" HTTP_PROXY="$proxy" HTTPS_PROXY="$proxy"} \
    SSL_CERT_FILE=/etc/ssl/certs/ca-certificates.crt \
    CURL_CA_BUNDLE=/etc/ssl/certs/ca-certificates.crt \
    CARGO_HTTP_CAINFO=/etc/ssl/certs/ca-certificates.crt \
    bash -euo pipefail -c '
      RUST_DIR=/opt/jaquay-anneal/rust
      LEAN_DIR=/opt/jaquay-anneal/lean
      SRC=/opt/jaquay-anneal/src
      mkdir -p /opt/jaquay-anneal/bin
      if [ ! -x /opt/jaquay-anneal/bin/anneal-rustc-capture ]; then
        RUSTC="$RUST_DIR/bin/rustc" \
        RUSTFLAGS="-Lnative=$RUST_DIR/lib -Clink-arg=-Wl,-rpath,$RUST_DIR/lib" \
        LD_LIBRARY_PATH="$RUST_DIR/lib" \
        "$RUST_DIR/bin/cargo" build --release --manifest-path "$SRC/Cargo.toml" -p anneal-rustc-capture
        cp "$SRC/target/release/anneal-rustc-capture" /opt/jaquay-anneal/bin/anneal-rustc-capture
      fi
      if [ ! -x /opt/jaquay-anneal/bin/cargo-anneal ]; then
        RUSTC="$RUST_DIR/bin/rustc" \
        LD_LIBRARY_PATH="$RUST_DIR/lib" \
        "$RUST_DIR/bin/cargo" build --release --manifest-path "$SRC/Cargo.toml" -p cargo-anneal --no-default-features
        cp "$SRC/target/release/cargo-anneal" /opt/jaquay-anneal/bin/cargo-anneal
      fi
      if [ ! -x /opt/jaquay-anneal/bundle/bin/anneal-rustc-capture ]; then
        rm -rf /opt/jaquay-anneal/bundle /opt/jaquay-anneal/pack-work
        mkdir -p /opt/jaquay-anneal/pack-work
        bash "$SRC/ci/pack_omnibus_archive.sh" \
          --platform linux \
          --rust-toolchain "$RUST_DIR" \
          --lean-toolchain "$LEAN_DIR" \
          --rust-target aarch64-unknown-linux-gnu \
          --libz /lib/aarch64-linux-gnu/libz.so.1 \
          --libgcc-s /lib/aarch64-linux-gnu/libgcc_s.so.1 \
          --lean-exec "$LEAN_DIR/bin/lean" \
          --rustc-capture-bin /opt/jaquay-anneal/bin/anneal-rustc-capture \
          --anneal-root "$SRC" \
          --work-dir /opt/jaquay-anneal/pack-work \
          --stage-dir /opt/jaquay-anneal/bundle \
          --prebuild-jobs 8
        rm -rf /opt/jaquay-anneal/pack-work
      fi
      /opt/jaquay-anneal/bin/cargo-anneal --version
    '
}

# Validates a Receipt v3 JSON file; prints status / taints / sandbox / units.
check_receipt() {
  python3 - "$1" <<'PY'
import json, sys
path = sys.argv[1]
try:
    r = json.load(open(path, encoding="utf-8"))
except Exception as e:
    print(f"receipt: unreadable JSON ({e})"); sys.exit(1)
def walk(o, p=""):
    if isinstance(o, dict):
        for k, v in o.items():
            yield f"{p}/{k}", k, v
            yield from walk(v, f"{p}/{k}")
    elif isinstance(o, list):
        for i, v in enumerate(o):
            yield from walk(v, f"{p}[{i}]")
items = list(walk(r))
ok = True
sv = r.get("schema_version")
print(f"receipt: schema_version = {sv}")
if sv != 3:
    print("receipt: FAIL expected schema_version == 3"); ok = False
statuses = [(p, v) for p, k, v in items if k == "status" and isinstance(v, str)]
for p, v in statuses:
    print(f"receipt: status {p} = {v}")
top = r.get("status") if isinstance(r.get("status"), str) else (statuses[0][1] if statuses else None)
if top is None or not top.endswith("verified") or "unverified" in top or "not_verified" in top:
    print(f"receipt: FAIL overall status is {top!r}, expected *_verified"); ok = False
taints = [(p, v) for p, k, v in items if k in ("taint_reasons", "taints")]
if not taints:
    print("receipt: FAIL no taint_reasons/taints field found (cannot confirm untainted)"); ok = False
for p, v in taints:
    print(f"receipt: taints {p} = {json.dumps(v)}")
    if v not in ([], {}, None):
        print("receipt: FAIL receipt is tainted"); ok = False
for p, k, v in items:
    if k in ("elaboration_sandbox", "scope", "verified_units", "units", "roots"):
        s = json.dumps(v)
        print(f"receipt: {p} = {s[:400]}{'...' if len(s) > 400 else ''}")
sys.exit(0 if ok else 1)
PY
}

anneal_requests() {
  echo "anneal-request.json"
  if [[ -d proofs/jaquay-kernel/requests ]]; then
    find proofs/jaquay-kernel/requests -name '*.json' -not -name '._*' | LC_ALL=C sort
  fi
}

run_anneal_one() {
  local backend="$1" req="$2" receipt="$3" rc=0
  if [[ "$backend" == "native" ]]; then
    cargo anneal verify --request "$req" --receipt-out "$receipt" || rc=$?
  else
    # Stream a clean snapshot of the tree into the native arm64 Linux VM (zero Rosetta, zero proxy).
    COPYFILE_DISABLE=1 tar -c --exclude ./target --exclude ./.git --exclude '*/.lake' \
      --exclude '._*' --exclude '*/artifacts' -f - . \
    | guest bash -euo pipefail -c '
        rm -rf /tmp/jaquay-work && mkdir -p /tmp/jaquay-work && cd /tmp/jaquay-work && tar -xf - 2>/dev/null
        rc=0
        /opt/jaquay-anneal/bin/cargo-anneal verify \
          --request "'"$req"'" \
          --capture /opt/jaquay-anneal/bundle/bin/anneal-rustc-capture \
          --sysroot /opt/jaquay-anneal/bundle/rust \
          --lean /opt/jaquay-anneal/bundle/lean/bin/lean \
          --prebuilt-dir /opt/jaquay-anneal/bundle/share/anneal/prebuilt \
          --lean-memory-mb 6144 \
          --receipt-out /tmp/jaquay-work/receipt.json 1>&2 || rc=$?
        if [ -s /tmp/jaquay-work/receipt.json ]; then cat /tmp/jaquay-work/receipt.json; fi
        exit $rc' >"$receipt" || rc=$?
  fi
  return $rc
}

stage_anneal() {
  stage anneal "official google/anneal cargo-anneal@$ANNEAL_VERSION (Receipt v3)"
  if [[ "$ANNEAL_MODE" == "skip" ]]; then
    skip "anneal (--no-anneal)"
    return
  fi

  if [[ $SETUP_ANNEAL -eq 1 ]]; then
    if ! setup_lima; then
      fail "anneal setup (Lima backend provisioning)"
      return
    fi
  fi

  local backend=""
  if [[ "$BACKEND" == "native" || "$BACKEND" == "auto" ]] && native_available; then
    backend="native"
  elif [[ "$BACKEND" == "lima" || "$BACKEND" == "auto" ]] && lima_ready; then
    backend="lima"
  fi

  if [[ -z "$backend" ]]; then
    local why vmst
    vmst="$(lima_status)"
    why="no Anneal backend: \`cargo anneal\` not on PATH and Lima VM '$VM' is $vmst / not provisioned (run scripts/verify-local.sh --setup-anneal)"
    if [[ "$ANNEAL_MODE" == "require" ]]; then
      fail "anneal: $why"
    else
      skip "anneal: $why"
    fi
    return
  fi
  echo "    backend: $backend"

  mkdir -p "$RECEIPT_DIR"
  local req name receipt
  while IFS= read -r req; do
    name="$(basename "$req" .json)"
    receipt="$RECEIPT_DIR/$name.receipt.json"
    rm -f "$receipt"
    echo "    cargo anneal verify --request $req --receipt-out ${receipt#"$ROOT"/}"
    if run_anneal_one "$backend" "$req" "$receipt"; then
      if check_receipt "$receipt"; then
        pass "anneal $req -> Receipt v3 verified, untainted (${receipt#"$ROOT"/})"
      else
        fail "anneal $req -> receipt check failed (${receipt#"$ROOT"/})"
      fi
    else
      [[ -s "$receipt" ]] && check_receipt "$receipt" || true
      fail "anneal $req -> cargo anneal verify exited non-zero"
    fi
  done < <(anneal_requests)
}

# ---------------------------------------------------------------------------------------------
want rust && stage_rust
want examples && stage_examples
want lean && stage_lean
want lean-oracle && stage_lean_oracle
want anneal && stage_anneal
finish
