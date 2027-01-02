# Strict replay of LiteralSeam

Actual native import: Paper.Grassmann from the read-only assembled #1639 project, same original Paper overlay/formal digest as the upstream pin described in ACTUAL_INITIAL_SCHEDULE_SOURCE_CORRECTION. Lean 4.32.0 strict isolated CPU7 replay against the existing compiled import; corrected singleton process completed with exit 0 and emitted an olean. The earlier failed attempt is not a pass; this receipt is for the source below, after the explicit Fin 4 × Fin 3 product type-change fix.

SHA256:
- LiteralSeam.lean: 1224bd1266ad1c3974bd14d8cf2f1e65957c348fb4db7f01644faa323a38b1c2
- LiteralSeam.strict.log: cda6cefce25c1227591ab5c7fad35a93e435d4cd71e3216308399edca89ea64e
- emitted LiteralSeam.olean: 924aba0c644e78c3cbb1a970967b52758bfcb9ad668f0f30d5e87c30c74bc808
- native existing Paper.Grassmann.olean: ff46402fce2da6fdad846d4d55e61d2926ce19736036776f2ec53d2272c9b835

All printed theorem axiom reports are exactly propext, Classical.choice, Quot.sound. One lint warning: unused Fintype S on seam_transpose. This is not a warning-as-error replay.

The seam determinant is exactly 1 because each site has 12 spin-color slots and the site sign squares to 1. The actual Paper Gaussian and Berezin substitution give the unnormalized equality for any matrix A and arbitrary Grassmann F, and for every ordered word the sign is its complete product of site signs. This strict leaf does not prove the actual Wilson-kernel seam conjugacy or a target Step completion. The separate strict SeamChange leaf and remaining native source registration are distinct.
