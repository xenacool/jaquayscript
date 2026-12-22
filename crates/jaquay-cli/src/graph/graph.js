
(() => {
  // 1. Accessible Tablist
  const tabs = Array.from(document.querySelectorAll('[role="tab"]'));
  const panels = Array.from(document.querySelectorAll('[role="tabpanel"]'));

  function selectTab(tab, focusTab) {
    for (const t of tabs) {
      const active = t === tab;
      t.setAttribute('aria-selected', active ? 'true' : 'false');
      t.tabIndex = active ? 0 : -1;
    }
    for (const p of panels) {
      const active = p.getAttribute('aria-labelledby') === tab.id;
      if (active) p.removeAttribute('hidden');
      else p.setAttribute('hidden', 'until-found');
    }
    if (focusTab) tab.focus();
  }

  for (const tab of tabs) {
    tab.addEventListener('click', () => selectTab(tab, false));
    tab.addEventListener('keydown', (e) => {
      const idx = tabs.indexOf(tab);
      let next = null;
      if (e.key === 'ArrowRight') next = tabs[(idx + 1) % tabs.length];
      else if (e.key === 'ArrowLeft') next = tabs[(idx - 1 + tabs.length) % tabs.length];
      else if (e.key === 'Home') next = tabs[0];
      else if (e.key === 'End') next = tabs[tabs.length - 1];
      if (next) {
        e.preventDefault();
        selectTab(next, true);
      }
    });
  }

  for (const panel of panels) {
    panel.addEventListener('beforematch', () => {
      const owner = document.getElementById(panel.getAttribute('aria-labelledby'));
      if (owner) selectTab(owner, false);
    });
  }

  // 2. Modern Copy Buttons (Invoker Commands + click fallback + legacyCopy + live status)
  const copyTimers = new WeakMap();
  let lastCopyMessage = '';

  function legacyCopy(text) {
    const prevFocus = document.activeElement;
    const field = Object.assign(document.createElement('textarea'), { value: text });
    field.setAttribute('readonly', '');
    field.style.cssText = 'position:fixed;inset-block-start:0;opacity:0';
    document.body.append(field);
    field.select();
    try {
      return document.execCommand('copy');
    } finally {
      field.remove();
      if (prevFocus && typeof prevFocus.focus === 'function') {
        prevFocus.focus({ preventScroll: true });
      }
    }
  }

  function reportCopy(button, ok) {
    const tip = button.nextElementSibling;
    clearTimeout(copyTimers.get(button));
    let message = ok ? 'Copied' : 'Copy failed';
    if (message === lastCopyMessage) message += '\u00A0';
    lastCopyMessage = message;
    if (tip) {
      tip.textContent = '';
      requestAnimationFrame(() => { tip.textContent = message; });
      copyTimers.set(button, setTimeout(() => { tip.textContent = ''; }, 2000));
    }
  }

  async function runCopy(button, target) {
    const text = (target.textContent || '').trim();
    if (!text) return;
    try {
      await navigator.clipboard.writeText(text);
      reportCopy(button, true);
    } catch (_) {
      reportCopy(button, legacyCopy(text));
    }
  }

  document.addEventListener('command', (event) => {
    if (event.command === '--copy' && event.source && event.target) {
      runCopy(event.source, event.target);
    }
  }, true);

  if (!('CommandEvent' in window)) {
    document.addEventListener('click', (event) => {
      if (event.defaultPrevented) return;
      const btn = event.target.closest('button[command="--copy"]');
      if (!btn) return;
      const target = document.getElementById(btn.getAttribute('commandfor'));
      if (target) runCopy(btn, target);
    });
  }

  // 3. Native <dialog closedby="any"> light-dismiss fallback for browsers without closedBy
  const cellDialog = document.getElementById('matrix-cell-dialog');
  if (cellDialog) {
    cellDialog.addEventListener('close', () => { cellDialog.returnValue = ''; });
    if (!('closedBy' in HTMLDialogElement.prototype)) {
      const outside = (e, dlg) => {
        const r = dlg.getBoundingClientRect();
        return e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom;
      };
      let pressedOut = false;
      cellDialog.addEventListener('pointerdown', (e) => { pressedOut = outside(e, cellDialog); });
      cellDialog.addEventListener('pointerup', (e) => {
        if (pressedOut && outside(e, cellDialog)) cellDialog.close();
      });
    }
  }

  // Parse embedded JSON payload
  const dataEl = document.getElementById('jaquay-graph-data');
  if (!dataEl) return;
  const data = JSON.parse(dataEl.textContent || '{}');
  const profile = data.profile || {};

  // 4. NavMap Reactivity Heatmap Overlay
  (function initHeatmap() {
    const regions = profile.regions || [];
    const svgHost = document.getElementById('heatmap-svg-host');
    const inspector = document.getElementById('hm-inspector');
    const rampEl = document.getElementById('hm-ramp');
    const legendLbl = document.getElementById('hm-legend-label');
    const metricBtns = Array.from(document.querySelectorAll('[data-hm-metric]'));
    if (!svgHost || !regions.length) return;

    const byRegion = new Map(regions.map(r => [r.region, r]));
    const maxEntropy = Math.max(0.01, ...regions.map(r => r.max_unobserved_entropy_bits || 0));
    let currentMetric = 'visit_mass';

    function colorFor(metric, ratio) {
      const t = Math.max(0, Math.min(1, ratio));
      if (metric === 'visit_mass') {
        const l = 92 - t * 44;
        return `hsl(220, 78%, ${l.toFixed(0)}%)`;
      } else if (metric === 'wildcard') {
        const l = 93 - t * 42;
        return `hsl(36, 88%, ${l.toFixed(0)}%)`;
      } else {
        const l = 93 - t * 44;
        return `hsl(345, 76%, ${l.toFixed(0)}%)`;
      }
    }

    function metricInfo(r, metric) {
      if (metric === 'visit_mass') {
        return { ratio: r.visit_mass, text: `${(r.visit_mass * 100).toFixed(0)}%` };
      } else if (metric === 'wildcard') {
        return { ratio: r.wildcard_absorption_ratio, text: `WC ${(r.wildcard_absorption_ratio * 100).toFixed(0)}%` };
      } else {
        return {
          ratio: (r.max_unobserved_entropy_bits || 0) / maxEntropy,
          text: `${(r.max_unobserved_entropy_bits || 0).toFixed(1)}b`
        };
      }
    }

    function describeRegion(r) {
      if (!inspector || !r) return;
      inspector.replaceChildren();
      const strong = document.createElement('strong');
      strong.textContent = r.region + ': ';
      inspector.appendChild(strong);
      const summary = document.createTextNode(
        `${r.reachable_states} states | Visit ${(r.visit_mass * 100).toFixed(1)}% | Wildcard ${(r.wildcard_absorption_ratio * 100).toFixed(1)}% | Unobserved H ${(r.max_unobserved_entropy_bits || 0).toFixed(2)} bits | Unused active vars: ` +
        (r.unused_active_vars && r.unused_active_vars.length ? r.unused_active_vars.join(', ') : 'none')
      );
      inspector.appendChild(summary);
    }

    const navSvgEl = svgHost.querySelector('svg');
    const ns = navSvgEl ? navSvgEl.namespaceURI : null;
    const groups = Array.from(svgHost.querySelectorAll('.nav-node[data-region]'));
    for (const g of groups) {
      const rname = g.getAttribute('data-region');
      const r = byRegion.get(rname);
      if (!r) continue;
      g.setAttribute('tabindex', '0');
      g.setAttribute('role', 'button');
      g.setAttribute('aria-label', `${rname}: ${(r.visit_mass * 100).toFixed(1)}% visit mass`);
      if (ns) {
        const title = document.createElementNS(ns, 'title');
        title.textContent = `${rname} — Visit ${(r.visit_mass * 100).toFixed(1)}%, Wildcard ${(r.wildcard_absorption_ratio * 100).toFixed(1)}%, Unused: ${(r.unused_active_vars || []).join(', ') || 'none'}`;
        g.appendChild(title);
      }
      g.addEventListener('mouseenter', () => describeRegion(r));
      g.addEventListener('focus', () => describeRegion(r));
      g.addEventListener('click', () => describeRegion(r));
    }

    function applyHeatmap(metric) {
      currentMetric = metric;
      for (const b of metricBtns) {
        b.setAttribute('aria-pressed', b.dataset.hmMetric === metric ? 'true' : 'false');
      }
      if (rampEl && legendLbl) {
        if (metric === 'visit_mass') {
          rampEl.style.background = 'linear-gradient(90deg, hsl(220,78%,92%), hsl(220,78%,48%))';
          legendLbl.textContent = 'Region Visit Mass (exact SIVI policy hit %)';
        } else if (metric === 'wildcard') {
          rampEl.style.background = 'linear-gradient(90deg, hsl(36,88%,93%), hsl(36,88%,51%))';
          legendLbl.textContent = 'Wildcard Absorption Rate (bound <<match>> fallback %)';
        } else {
          rampEl.style.background = 'linear-gradient(90deg, hsl(345,76%,93%), hsl(345,76%,49%))';
          legendLbl.textContent = 'Max Unobserved World Entropy H(W | W_obs) in bits';
        }
      }
      for (const g of groups) {
        const rname = g.getAttribute('data-region');
        const r = byRegion.get(rname);
        if (!r) continue;
        const info = metricInfo(r, metric);
        const rect = g.querySelector('rect');
        if (rect) {
          rect.style.fill = colorFor(metric, info.ratio);
          const textEl = g.querySelector('text:not(.nav-badge):not(.hm-pill)');
          if (textEl) textEl.style.fill = info.ratio > 0.55 ? '#ffffff' : '#0f172a';
        }
        let pill = g.querySelector('.hm-pill');
        if (!pill && rect && ns) {
          const rx = parseFloat(rect.getAttribute('x') || '0');
          const ry = parseFloat(rect.getAttribute('y') || '0');
          const rw = parseFloat(rect.getAttribute('width') || '116');
          const rh = parseFloat(rect.getAttribute('height') || '36');
          pill = document.createElementNS(ns, 'text');
          pill.setAttribute('class', 'hm-pill');
          pill.setAttribute('x', String(rx + rw / 2));
          pill.setAttribute('y', String(ry + rh + 13));
          pill.setAttribute('text-anchor', 'middle');
          g.appendChild(pill);
        }
        if (pill) pill.textContent = info.text;
      }
    }

    for (const b of metricBtns) {
      b.addEventListener('click', () => applyHeatmap(b.dataset.hmMetric));
    }
    applyHeatmap(currentMetric);
  })();

  // 5. Sankey / Alluvial Flow SVG Renderer
  (function initSankey() {
    const host = document.getElementById('sankey-svg-host');
    const svg = document.getElementById('sankey-svg');
    const inspector = document.getElementById('sankey-inspector');
    const sankey = profile.sankey;
    if (!host || !svg || !sankey || !sankey.nodes || !sankey.nodes.length) {
      if (host) {
        const p = document.createElement('p');
        p.className = 'muted';
        p.textContent = 'No probability-mass flows to render for this program.';
        host.replaceChildren(p);
      }
      return;
    }

    const ns = svg.namespaceURI;
    const cols = sankey.columns || ['Col 0', 'Col 1', 'Col 2', 'Col 3'];
    const byCol = cols.map(() => []);
    for (const n of sankey.nodes) {
      const c = Math.max(0, Math.min(cols.length - 1, n.col || 0));
      byCol[c].push(n);
    }

    const width = 940;
    const nodeW = 16;
    const padX = 24;
    const topY = 34;
    const gapY = 10;
    const maxPerCol = Math.max(1, ...byCol.map(a => a.length));
    const plotH = Math.max(240, maxPerCol * 36);
    const height = topY + plotH + 24;
    const colSpan = cols.length > 1 ? (width - 2 * padX - 180) / (cols.length - 1) : 0;

    svg.replaceChildren();
    svg.setAttribute('viewBox', `0 0 ${width} ${height}`);

    const statusColor = (st) => {
      if (st === 'dead') return '#dc2626';
      if (st === 'wildcard') return '#d97706';
      if (st === 'rare') return '#0284c7';
      return '#2563eb';
    };

    // Position nodes column-by-column
    const pos = new Map();
    for (let c = 0; c < cols.length; c++) {
      const x = padX + c * colSpan;
      const hdr = document.createElementNS(ns, 'text');
      hdr.setAttribute('class', 'sankey-col-hdr');
      hdr.setAttribute('x', String(x));
      hdr.setAttribute('y', '18');
      hdr.textContent = cols[c];
      svg.appendChild(hdr);

      const list = byCol[c];
      if (!list.length) continue;
      const totalMass = list.reduce((s, n) => s + Math.max(0.03, n.mass || 0), 0);
      const availH = Math.max(80, plotH - gapY * Math.max(0, list.length - 1));
      let y = topY;
      for (const n of list) {
        const w = Math.max(0.03, n.mass || 0);
        const h = Math.max(18, (w / totalMass) * availH);
        pos.set(n.id, { x, y, h, node: n, outOff: 0, inOff: 0 });
        y += h + gapY;
      }
    }

    function showSankeyInfo(titleText, bodyText) {
      if (!inspector) return;
      inspector.replaceChildren();
      const s = document.createElement('strong');
      s.textContent = titleText + ': ';
      inspector.appendChild(s);
      inspector.appendChild(document.createTextNode(bodyText));
    }

    // Draw ribbons first
    for (const lk of (sankey.links || [])) {
      const src = pos.get(lk.source);
      const dst = pos.get(lk.target);
      if (!src || !dst) continue;
      const sw = Math.max(2, Math.min(28, (lk.value || 0) * 44 + 1.5));
      const x0 = src.x + nodeW;
      const x1 = dst.x;
      const y0 = src.y + Math.min(src.h - sw / 2, src.outOff + sw / 2);
      const y1 = dst.y + Math.min(dst.h - sw / 2, dst.inOff + sw / 2);
      src.outOff = Math.min(src.h, src.outOff + sw * 0.65);
      dst.inOff = Math.min(dst.h, dst.inOff + sw * 0.65);
      const cx = (x0 + x1) / 2;

      const path = document.createElementNS(ns, 'path');
      path.setAttribute('class', 'sankey-link');
      path.setAttribute('tabindex', '0');
      path.setAttribute('d', `M ${x0.toFixed(1)} ${y0.toFixed(1)} C ${cx.toFixed(1)} ${y0.toFixed(1)}, ${cx.toFixed(1)} ${y1.toFixed(1)}, ${x1.toFixed(1)} ${y1.toFixed(1)}`);
      path.setAttribute('stroke', statusColor(lk.status));
      path.setAttribute('stroke-width', sw.toFixed(1));
      if (lk.status === 'dead') path.setAttribute('stroke-dasharray', '4 4');
      const tip = document.createElementNS(ns, 'title');
      const desc = `${src.node.label} -> ${dst.node.label}: policy ${(lk.value * 100).toFixed(2)}%, mdp_max ${(lk.mdp_max * 100).toFixed(2)}% [${lk.status.toUpperCase()}]`;
      tip.textContent = desc;
      path.appendChild(tip);
      path.addEventListener('mouseenter', () => showSankeyInfo('Flow Ribbon', desc));
      path.addEventListener('focus', () => showSankeyInfo('Flow Ribbon', desc));
      svg.appendChild(path);
    }

    // Draw nodes on top
    for (const [, p] of pos) {
      const n = p.node;
      const rect = document.createElementNS(ns, 'rect');
      rect.setAttribute('class', 'sankey-node-rect');
      rect.setAttribute('tabindex', '0');
      rect.setAttribute('x', p.x.toFixed(1));
      rect.setAttribute('y', p.y.toFixed(1));
      rect.setAttribute('width', String(nodeW));
      rect.setAttribute('height', p.h.toFixed(1));
      rect.setAttribute('rx', '3');
      rect.setAttribute('fill', statusColor(n.status));
      const tip = document.createElementNS(ns, 'title');
      const desc = `${n.label} — policy ${(n.mass * 100).toFixed(2)}%, mdp_max ${(n.mdp_max * 100).toFixed(2)}% [${n.status.toUpperCase()}] (${n.detail})`;
      tip.textContent = desc;
      rect.appendChild(tip);
      rect.addEventListener('mouseenter', () => showSankeyInfo(n.label, desc));
      rect.addEventListener('focus', () => showSankeyInfo(n.label, desc));
      svg.appendChild(rect);

      const lbl = document.createElementNS(ns, 'text');
      lbl.setAttribute('class', 'sankey-node-label');
      lbl.setAttribute('x', String(p.x + nodeW + 6));
      lbl.setAttribute('y', String(p.y + Math.min(p.h / 2 + 4, 15)));
      const tag = n.status === 'dead' ? ' [DEAD]' : n.status === 'rare' ? ' [RARE]' : n.status === 'wildcard' ? ' [WC]' : '';
      const short = n.label.length > 22 ? n.label.slice(0, 21) + '…' : n.label;
      lbl.textContent = `${short} (${(n.mass * 100).toFixed(1)}%)${tag}`;
      svg.appendChild(lbl);
    }
  })();

  // 6. Clickable 2D / 4D Reachable Matrix Grid + Native <dialog> Inspector
  (function initMatrix() {
    const host = document.getElementById('matrix-grid-host');
    const mx = profile.matrix;
    if (!host || !mx || !mx.vars || !mx.vars.length) {
      if (host) {
        const p = document.createElement('p');
        p.className = 'muted';
        p.textContent = 'No scalar state variables available for matrix grid projection.';
        host.appendChild(p);
      }
      return;
    }

    const filterBtns = Array.from(document.querySelectorAll('[data-mx-filter]'));
    const swapBtn = document.getElementById('mx-swap-axes');
    let activeFilter = 'all';
    let swapXY = false;

    const dlgTitle = document.getElementById('matrix-dialog-title');
    const dlgMeta = document.getElementById('matrix-dialog-meta');
    const dlgTrace = document.getElementById('matrix-dialog-trace');
    const dlgMatch = document.getElementById('matrix-match-snippet');
    const dlgAmbient = document.getElementById('matrix-ambient-snippet');

    function openCellDialog(cell) {
      if (!cellDialog) return;
      const pairs = mx.vars.map((v, i) => `${v}=${cell.tuple[i]}`).join(', ');
      if (dlgTitle) dlgTitle.textContent = `(${pairs})`;
      if (dlgMeta) {
        dlgMeta.replaceChildren();
        const badge = document.createElement('span');
        badge.className = 'badge ' + (cell.badge === 'Specialized' ? 'pass' : cell.badge === 'Wildcard' ? 'warn' : 'info');
        badge.textContent = cell.badge;
        const c1 = document.createElement('span');
        c1.className = 'meta-chip';
        c1.textContent = `Policy Mass: ${(cell.policy_mass * 100).toFixed(2)}% [${(cell.policy_mass_lo * 100).toFixed(1)}%, ${(cell.policy_mass_hi * 100).toFixed(1)}%]`;
        const c2 = document.createElement('span');
        c2.className = 'meta-chip';
        c2.textContent = `MDP Max: ${(cell.mdp_max * 100).toFixed(2)}%`;
        const c3 = document.createElement('span');
        c3.className = 'meta-chip';
        c3.textContent = `States: ${cell.state_count}`;
        const c4 = document.createElement('span');
        c4.className = 'badge ' + (cell.trace_replayed ? 'pass' : 'warn');
        c4.textContent = cell.trace_replayed ? 'Kernel Replay Verified' : 'Trace Unverified';
        dlgMeta.append(badge, c1, c2, c3, c4);
      }
      if (dlgTrace) {
        dlgTrace.replaceChildren();
        for (const [idx, step] of (cell.witness_trace || []).entries()) {
          const li = document.createElement('li');
          const codeA = document.createElement('code');
          codeA.textContent = `[#${idx}] ${step.action}`;
          const spanS = document.createElement('span');
          spanS.className = 'muted';
          spanS.textContent = ' — ' + step.state_summary;
          li.append(codeA, spanS);
          dlgTrace.appendChild(li);
        }
      }
      if (dlgMatch) dlgMatch.textContent = cell.match_snippet || '';
      if (dlgAmbient) dlgAmbient.textContent = cell.ambient_snippet || '';
      cellDialog.showModal();
    }

    function cellMatchesFilter(cell) {
      if (activeFilter === 'all') return true;
      if (activeFilter === 'reachable') return cell.reachable;
      return cell.badge === activeFilter;
    }

    function makeCellEl(cell, titleOverride) {
      if (!cell || !cell.reachable) {
        const div = document.createElement('div');
        div.className = 'mx-cell-unreach';
        div.textContent = '—';
        return div;
      }
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'mx-cell-btn';
      const alpha = (0.08 + Math.min(1, Math.sqrt(cell.policy_mass || 0)) * 0.42).toFixed(2);
      if (cell.badge === 'Specialized') btn.style.background = `rgba(22, 163, 74, ${alpha})`;
      else if (cell.badge === 'Wildcard') btn.style.background = `rgba(217, 119, 6, ${alpha})`;
      else btn.style.background = `rgba(2, 132, 199, ${alpha})`;

      if (titleOverride) {
        const t = document.createElement('span');
        t.textContent = titleOverride;
        btn.appendChild(t);
      }
      const pct = document.createElement('span');
      pct.className = 'mx-cell-pct';
      pct.textContent = `${(cell.policy_mass * 100).toFixed(1)}%`;
      const tag = document.createElement('span');
      tag.className = `mx-cell-tag mx-tag-${cell.badge}`;
      tag.textContent = cell.badge === 'Specialized' ? 'SPEC' : cell.badge === 'Wildcard' ? 'WILDCARD' : 'UNOBS';
      btn.append(pct, tag);
      btn.addEventListener('click', () => openCellDialog(cell));
      return btn;
    }

    const cellLookup = new Map(mx.cells.map(c => [c.tuple.join('\u0000'), c]));

    function renderMatrix() {
      host.replaceChildren();
      const filtered = mx.cells.filter(cellMatchesFilter);
      if (!filtered.length) {
        const p = document.createElement('p');
        p.className = 'muted';
        p.textContent = 'No matrix cells match the active filter.';
        host.appendChild(p);
        return;
      }

      // Compact treemap/cards mode when capped OR 1D
      if (mx.cartesian_capped || mx.vars.length === 1) {
        const wrap = document.createElement('div');
        wrap.className = 'mx-treemap';
        for (const c of filtered) {
          const lbl = mx.vars.map((v, i) => `${v}=${c.tuple[i]}`).join(', ');
          wrap.appendChild(makeCellEl(c, lbl));
        }
        host.appendChild(wrap);
        return;
      }

      // 2D, 3D (faceted), or 4D (2D x 2D small multiples)
      const rowIdx = swapXY ? 1 : 0;
      const colIdx = swapXY ? 0 : 1;
      const rowVar = mx.vars[rowIdx];
      const colVar = mx.vars[colIdx];
      const rowDom = mx.var_domains[rowIdx] || [];
      const colDom = mx.var_domains[colIdx] || [];

      const facetCombos = [];
      if (mx.vars.length === 2) {
        facetCombos.push([]);
      } else if (mx.vars.length === 3) {
        for (const v2 of (mx.var_domains[2] || [])) facetCombos.push([v2]);
      } else {
        for (const v2 of (mx.var_domains[2] || [])) {
          for (const v3 of (mx.var_domains[3] || [])) facetCombos.push([v2, v3]);
        }
      }

      for (const fvals of facetCombos) {
        // Check if this facet has any cell passing filter
        let anyVisible = false;
        const gridRows = [];
        for (const rv of rowDom) {
          const rowCells = [];
          for (const cv of colDom) {
            const keyTuple = new Array(mx.vars.length);
            keyTuple[rowIdx] = rv;
            keyTuple[colIdx] = cv;
            for (let fi = 0; fi < fvals.length; fi++) keyTuple[2 + fi] = fvals[fi];
            const cell = cellLookup.get(keyTuple.join('\u0000'));
            const show = cell && cellMatchesFilter(cell);
            if (show) anyVisible = true;
            rowCells.push({ cell, show });
          }
          gridRows.push({ rv, rowCells });
        }
        if (!anyVisible) continue;

        const card = document.createElement('div');
        card.className = 'matrix-facet';
        if (fvals.length) {
          const h3 = document.createElement('h3');
          h3.textContent = fvals.map((val, i) => `${mx.vars[2 + i]} = ${val}`).join('  ·  ');
          card.appendChild(h3);
        }

        const tbl = document.createElement('table');
        tbl.className = 'mx-table';
        const thead = document.createElement('thead');
        const htr = document.createElement('tr');
        const corner = document.createElement('th');
        corner.scope = 'col';
        corner.textContent = `${rowVar} \\ ${colVar}`;
        htr.appendChild(corner);
        for (const cv of colDom) {
          const th = document.createElement('th');
          th.scope = 'col';
          th.textContent = cv;
          htr.appendChild(th);
        }
        thead.appendChild(htr);
        tbl.appendChild(thead);

        const tbody = document.createElement('tbody');
        for (const { rv, rowCells } of gridRows) {
          const tr = document.createElement('tr');
          const rth = document.createElement('th');
          rth.scope = 'row';
          rth.textContent = rv;
          tr.appendChild(rth);
          for (const { cell, show } of rowCells) {
            const td = document.createElement('td');
            td.appendChild(makeCellEl(show ? cell : null, null));
            tr.appendChild(td);
          }
          tbody.appendChild(tr);
        }
        tbl.appendChild(tbody);
        card.appendChild(tbl);
        host.appendChild(card);
      }
    }

    for (const b of filterBtns) {
      b.addEventListener('click', () => {
        activeFilter = b.dataset.mxFilter;
        for (const o of filterBtns) {
          o.setAttribute('aria-pressed', o === b ? 'true' : 'false');
        }
        renderMatrix();
      });
    }
    if (swapBtn) {
      swapBtn.addEventListener('click', () => {
        swapXY = !swapXY;
        renderMatrix();
      });
    }
    renderMatrix();
  })();

  // 7. Counterexample Scrubber (preserved)
  const cxList = data.counterexamples || [];
  if (!cxList.length) return;

  const selectEl = document.getElementById('cx-select');
  const rangeEl = document.getElementById('cx-range');
  const statusEl = document.getElementById('cx-status');
  const detailEl = document.getElementById('cx-detail');
  const stepsEl = document.getElementById('cx-steps');
  const diffBody = document.getElementById('cx-diff-body');
  const firstBtn = document.getElementById('cx-first');
  const prevBtn = document.getElementById('cx-prev');
  const nextBtn = document.getElementById('cx-next');
  const lastBtn = document.getElementById('cx-last');

  function parseSummary(summary) {
    const out = [];
    if (!summary) return out;
    let depth = 0;
    let start = 0;
    const parts = [];
    for (let i = 0; i < summary.length; i++) {
      const c = summary[i];
      if (c === '{' || c === '[' || c === '(') depth++;
      else if (c === '}' || c === ']' || c === ')') depth = Math.max(0, depth - 1);
      else if (c === ',' && depth === 0) {
        parts.push(summary.slice(start, i).trim());
        start = i + 1;
      }
    }
    if (start < summary.length) parts.push(summary.slice(start).trim());
    for (const part of parts) {
      const eq = part.indexOf('=');
      if (eq > 0) out.push([part.slice(0, eq).trim(), part.slice(eq + 1).trim()]);
      else if (part) out.push(['state', part]);
    }
    return out;
  }

  let currentCx = cxList.find(c => c.name === data.initial_counterexample) || cxList[0];
  let combined = [];
  let stepIdx = 0;

  function buildCombined(cx) {
    const stem = (cx.trace || []).map((s, i) => ({
      phase: 'stem', idx: i, action: s.action, state_summary: s.state_summary
    }));
    const cyc = (cx.cycle || []).map((s, i) => ({
      phase: 'cycle', idx: i, action: s.action, state_summary: s.state_summary
    }));
    return stem.concat(cyc);
  }

  function renderStep() {
    if (!combined.length) return;
    stepIdx = Math.max(0, Math.min(stepIdx, combined.length - 1));
    rangeEl.max = String(combined.length - 1);
    rangeEl.value = String(stepIdx);
    const cur = combined[stepIdx];
    const prev = stepIdx > 0 ? combined[stepIdx - 1] : null;
    const phaseTag = cur.phase === 'cycle' ? `Cycle #${cur.idx}` : `Step ${cur.idx}`;
    statusEl.textContent = `${phaseTag} (${stepIdx + 1}/${combined.length}): ${cur.action}`;
    detailEl.textContent = `${currentCx.detail} (kernel replay verified: ${currentCx.trace_replayed ? 'yes' : 'no'})`;

    const stepBtns = stepsEl.querySelectorAll('.trace-step-btn');
    stepBtns.forEach((b, i) => {
      if (i === stepIdx) b.setAttribute('aria-current', 'step');
      else b.removeAttribute('aria-current');
    });

    const curPairs = parseSummary(cur.state_summary);
    const prevMap = new Map(prev ? parseSummary(prev.state_summary) : []);
    diffBody.replaceChildren();
    for (const [k, v] of curPairs) {
      const tr = document.createElement('tr');
      const changed = prev && prevMap.has(k) && prevMap.get(k) !== v;
      if (changed) tr.className = 'diff-changed';
      const tdK = document.createElement('td');
      const codeK = document.createElement('code');
      codeK.textContent = k;
      tdK.appendChild(codeK);
      const tdV = document.createElement('td');
      const codeV = document.createElement('code');
      codeV.textContent = v;
      tdV.appendChild(codeV);
      const tdD = document.createElement('td');
      if (changed) {
        const badge = document.createElement('span');
        badge.className = 'badge warn';
        badge.textContent = `CHANGED (was ${prevMap.get(k)})`;
        tdD.appendChild(badge);
      } else {
        tdD.textContent = prev ? 'unchanged' : 'initial';
      }
      tr.append(tdK, tdV, tdD);
      diffBody.appendChild(tr);
    }
  }

  function loadCx(name) {
    currentCx = cxList.find(c => c.name === name) || cxList[0];
    combined = buildCombined(currentCx);
    stepIdx = 0;
    stepsEl.replaceChildren();
    combined.forEach((s, i) => {
      const li = document.createElement('li');
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'trace-step-btn';
      btn.textContent = (s.phase === 'cycle' ? `[CYCLE #${s.idx}] ` : `[#${s.idx}] `) + s.action;
      btn.addEventListener('click', () => { stepIdx = i; renderStep(); });
      li.appendChild(btn);
      stepsEl.appendChild(li);
    });
    renderStep();
  }

  if (selectEl) selectEl.addEventListener('change', () => loadCx(selectEl.value));
  rangeEl.addEventListener('input', () => { stepIdx = Number(rangeEl.value); renderStep(); });
  firstBtn.addEventListener('click', () => { stepIdx = 0; renderStep(); });
  prevBtn.addEventListener('click', () => { stepIdx = Math.max(0, stepIdx - 1); renderStep(); });
  nextBtn.addEventListener('click', () => { stepIdx = Math.min(combined.length - 1, stepIdx + 1); renderStep(); });
  lastBtn.addEventListener('click', () => { stepIdx = combined.length - 1; renderStep(); });

  loadCx(currentCx.name);
})();
