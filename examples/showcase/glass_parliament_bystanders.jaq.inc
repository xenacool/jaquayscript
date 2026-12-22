// Included zero-state-cost ambient bystanders for The Glass Parliament.
// Demonstrates Issue #12: multi-file `include` + read-only `ambient` nodes
// that react to live world state and emit parameterized host effects at zero BDD/BFS cost.

ambient title: GalleryWhispers
location: ParliamentFloor
---
<<match (faction, evidence, betrayed) exhaustive_reachable>>
    <<case (Artificers, Missing, false)>>
        Gallery: "The Artificers came empty-handed, yet the envoy stands beside them." #line:gal_art_miss_loyal
        <<emit GalleryMurmur("artificers_unbacked", 0)>>
    <<case (Artificers, Ledger, false)>>
        Gallery: "That ironclad ledger could seal the Guild Charter today!" #line:gal_art_led_loyal
        <<emit GalleryMurmur("artificers_strong", 2)>>
    <<case (Artificers, Forged, false)>>
        Gallery: "Whispers say the Artificers' seal looks freshly inked..." #line:gal_art_forg_loyal
        <<emit GalleryMurmur("artificers_suspect", 1)>>
    <<case (Artificers, Missing, true)>>
        Gallery: "The envoy was cast out before the bell even rang." #line:gal_art_miss_betr
        <<emit GalleryMurmur("artificers_scandal", 1)>>
    <<case (Artificers, Ledger, true)>>
        Gallery: "They hold the real ledger, yet they burned their own envoy!" #line:gal_art_led_betr
        <<emit GalleryMurmur("artificers_ruthless", 2)>>
    <<case (Artificers, Forged, true)>>
        Gallery: "A forged writ and a silenced envoy — blood in the glass!" #line:gal_art_forg_betr
        <<emit GalleryMurmur("artificers_coup", 3)>>
    <<case (Navigators, Missing, false)>>
        Gallery: "The Navigators brought no ledger, only their loyalty." #line:gal_nav_miss_loyal
        <<emit GalleryMurmur("navigators_unbacked", 0)>>
    <<case (Navigators, Ledger, false)>>
        Gallery: "The Fleet carries the true ledger into the chamber!" #line:gal_nav_led_loyal
        <<emit GalleryMurmur("navigators_strong", 2)>>
    <<case (Navigators, Forged, false)>>
        Gallery: "Navigators waving a forged charter — bold or foolish?" #line:gal_nav_forg_loyal
        <<emit GalleryMurmur("navigators_suspect", 1)>>
    <<case (Navigators, Missing, true)>>
        Gallery: "The Fleet betrayed the envoy with nothing to show for it." #line:gal_nav_miss_betr
        <<emit GalleryMurmur("navigators_scandal", 1)>>
    <<case (Navigators, Ledger, true)>>
        Gallery: "The Fleet seized the ledger and silenced the envoy!" #line:gal_nav_led_betr
        <<emit GalleryMurmur("navigators_ruthless", 2)>>
    <<case (Navigators, Forged, true)>>
        Gallery: "Forgery and betrayal under the Navigator banner!" #line:gal_nav_forg_betr
        <<emit GalleryMurmur("navigators_coup", 3)>>
<<endmatch>>
-> Listen closer <<check RumorSense>>
    <<pass>>
        Gallery: "The Speaker's clerk has already prepared six different wax seals." #line:gal_rumor_pass
    <<fail>>
        Gallery: "The echoing dome swallows the rest of the whispers." #line:gal_rumor_fail
    <<endcheck>>
-> Step back
    <<stop>>
===
