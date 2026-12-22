// Tutorial Chapter 7 include fragment: shared cast and helper predicate.
// Note the `.jaq.inc` suffix so whole-repo test scripts treat this as an
// included module rather than a standalone world.

actor Maren {
    home: Pier;
    status: Alive;
    disposition: int[-5..5] = 1;
    companion: true;
    in_party: true;
    killable: false;
}

tag BeaconReady = has_key && !beacon_lit;
