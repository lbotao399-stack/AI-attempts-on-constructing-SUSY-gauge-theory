# Completed second native tensor block: c-odd, axis-even (132)

Actual original physical N=6 beta8, AP odd screw, m=−1/5184, same q/s/r/w shared Wilson face and same frozen central exterior as ALLW-BLOCK11. No new law, Markov chain, GPU, production or Git. This is not a 710 fit or full G4 sign.

## Data: economical exact reuse, not a replacement fit

44 fixed rational q,s coordinates use the audited c-odd/axis-even Vandermonde from allw-condition.json. The actual w coordinates are (z,t)=(0,1),(3/5,4/5),(1,0), giving exact angular powers (1,z²,z⁴). Sign projection is the difference of c mirrors divided by 2|c|, averaged over the two proper axis mirrors. Counts across training and validation (148 angle/site cells):
- 70 new original verified 48-port angle/site evaluations, 280 physical branches; r raw degree5 tilted32 Haar integrated with the same exact polar-angular support and directed inverse residual as MIDDLE.
- 16 genuine previous native branch-angle measurements from ALLW-BANK.
- 18 genuine saved block11 physical branch quartets reprojected for the new parity block; no axis-odd polynomial substituted as new evidence.
- 44 genuinely physical z=1 values transported **exactly** by old 70 original node intervals. At w=+I, global SU2 conjugacy returns precisely the old p(x,y,qvec·svec) with qvec·svec=ab±|c|; evaluate the old audited coefficient inverse on this quantity for each c branch, then divide the actual difference by 2|c|. All eight old direct pole controls overlap their entire certified directed transports.

Eight disjoint heldout q,s sites × two w angles (7/25,24/25),(−8/17,15/17), with individually recorded input sources. Every heldout measurement is nonzero, and all 16 directed comparisons against the projected fit overlap. Maximum coefficient radius <1.590508e−9; heldout midpoint mismatch <2.9350e−18 and propagated total outward residual radius <4.084147e−12. The exact raw coefficient array from fixed 44×44 inverse and angular Vandermonde has all 132 coefficients (not copied from c-odd/axis-odd).

## Fully summed native harmonics

Input basis x^i a^j y^k b^l c d^m z^u with u=0,2,4 and j+l+m even. Shared argument is actual u_face=z(xy+ab+c)+t(ay−xb−d). The n0 term is exactly zero by relative azimuth c parity; the first n1 physical contribution is nonzero and separately computable using only its 2 z c kernel piece and true squared transverse moments. Directed n1 from full contraction overlaps independent n1 moment check. For all powers through n20, the original six-term multinomial with genuine conjugacy and transverse even-power conditions forces the remaining w sine exponent even. Exact tilted scalar and S²/azimuth Haar direct physical moment machinery is identical to the previous block, but this time no external t factor. The outward N20 remaining tail is <8.269e−17.

Use each vector of the actual finite sector moment coefficients composed directly with the stored dyadic spatial inverse and exact angular inverse before evaluating measured rows, plus independently paid exact Neumann inverse residual. No arbitrary “max width×132”. All-harmonic raw block [1.56130979753,1.58179961537]e−6, direct row uncertainty <1.024491e−8, inverse repair <1.230e−17. The true same-fibre unmarked denominator is strictly positive and <1658.539 from the already measured full four-link cap and actual full q/s/w tilted bare heat. This block therefore contributes >9.41376695e−10 to same-fibre normalized raw marker.

Together both complete c-odd blocks (220 coefficients) contribute [1.56304775051,1.58382706115]e−6 raw, normalized >9.42424577e−10. The 490 remaining **c-even** coefficients (294 axis-even, 196 axis-odd) and exterior physical integration can change the full marker sign. Nothing here certifies G4 or the entire thermal ensemble.

## Exact replay paths

From this directory and pinned sibling native source:
```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B -W error allw-block10.py ../e07_screw_lowN_true_shared_face/native.py ../legacy >allw-block10.jsonl
python -B -W error allw-block10-join.py >allw-block10-result.json
python -B -W error allw-block10-integrate.py >allw-block10-integrate.json
```
Short replay uses saved actual raw row receipt and verified previously supplied block11 full-harmonic receipt; it does not require additional native factors.
