# Positive oriented Pfaffian at the prescribed negative test mass

Verified using the original N=4 thermal Wilson-Majorana Dirac/source operator with pinned 9862aa2a dependencies. Fixed noncommuting spatial links are unchanged. All time links are identity except possibly the time link based at site 0. The mark is the full-probe chi trace at source–sink separation 1. The test mass is -1/768 as requested; the #53 Ward ensemble README instead specifies N=6 with center -1/5184. The evidence here does not identify an actual tuned mass.

For an identity temporal gauge field with the antiperiodic seam, on N=4 the Hermitian part of the temporal Wilson term is bounded below by 1-cos(pi/4) > 1/4. Every spatial Hermitian Wilson term is nonnegative (one minus the Hermitian part of a unitary covariant shift). At the nontrivial rational node (180/181,19/181,0,0), or on the shortest axis-angle path from identity to that node, the changed adjoint transport obeys ||R-I|| <= 38/181. The full changed hopping operator has norm at most that value: its two blocks send opposite endpoints to each other, and each spin projector has operator norm one. Hence the Hermitian part of the massive Dirac operator is bounded below by m+1/4-38/181, which at m=-1/768 is exactly 5387/139008 > 0. The same lower bound holds for every m between -1/768 and 1. At m=1, arbitrary gauge fields give Hermitian part at least 1, and the oriented Pfaffian is positive by continuation from the free operator or the positive mass ray. The real oriented Pfaffian cannot cross zero on the verified paths, so the positive square root of the exact rational determinant ratio has the correct sign.

This proves orientation on these fixed fields and paths; it does not rule out other fields or masses with Pfaffian zeros. The finite calculation is not a gauge integral, mass bracket, or B08 closure.

## Fixed reproducibility

In an isolated directory use the prior positive-mass runner and native
dependencies from the exact-node note (pristine upstream `9862aa2a...`).
Generate the separate variant with
`patch -s -o ward_n4_chi_negative.py ward_n4_chi_exact.py ward-n4-chi-negative.patch`.
Then `OPENBLAS_NUM_THREADS=1 python -W error -B ward_n4_chi_negative.py`.
Compare its output file `ward-n4-chi-exact-receipt.json` to the committed
`ward-n4-chi-negative-receipt.json`; keep a scratch copy to avoid overwriting
the positive-mass receipt. The runner variant SHA256 is
`5ceb5b610bd13314efc6889ac583fae92280751b9275aa250b18d590fead18fe`.
Independent run 156s, free impulse residual 256/256 exactly zero,
nodes rank 32/40, native χ errors 5.64e−18/3.47e−18, receipt bit-identical
to first run SHA256
`f8fdaf6dffcf5c9cc9e84dcaebd93fb10b5b01c690a442e161a794c21b03f875`.
χ changes sign across the **two gauge fields at the same mass**, not
two masses with the same ensemble. This does not qualify a B08 endpoint.
