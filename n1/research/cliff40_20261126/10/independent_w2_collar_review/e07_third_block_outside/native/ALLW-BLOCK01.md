# Third complete native 710-route block: c-even, axis-odd (196)

Original N6 beta8, m=−1/5184, AP odd screw at the actual shared q,s,w Wilson face; all active physical q,s,r,w integrate over full original Haar support. The block's strict sign is negative. The sum of the three measured blocks is strictly positive, still missing 294 c-even/axis-even coefficients. No full G4 or thermal sign claim, no Git.

## Actual input and non-fitted checks

The pinned c-even/axis-odd 98×98 spatial interpolation uses angle weights zt,z³t at (3/5,4/5),(5/13,12/13). Each input is a normalized c-even and axis-odd projection of the real original post-r raw four-branch quartets. Reuse is strictly raw and physical: 16 measured prior bank angle/sites, 22 prior block11 real angle/site quartets, 9 prior block10 real angle/site quartets, reprojected with this parity; no archived fitted coefficient is treated as data. The other 169 angle/site rows (676 original physical branches) were evaluated with the same original 48-port residual and degree-five exact tilted r32 integration. 10 *new* q,s holdout sites strictly disjoint from all training (two unused w-angle directions per site, z=7/25 and z=−8/17) pass 20/20 independent interval intersections; holdout source is never reused. The exact coefficient radius upper is <3.038334e−8. Max heldout midpoint mismatch <2.986e−19 with individually propagated full radius <3.059514e−12. The exact angular and checked dyadic spatial inverse use the same proofs as earlier blocks.

## Original all-harmonic result and same-fibre normalization

The polynomial is x^i a^j y^k b^l d^m z^u t, u=1,3, with j+l+m odd. Expand the physical six terms u_face=z(xy+ab+c)+t(ay−xb−d) against each U_n and the nonnegative actual heat-series weights. Terms with odd total azimuth c,d or axis powers vanish. With no external c factor, the surviving c powers are even; the surviving t powers are also even. n0 is exactly zero, n1 isolated check uses only the axis-odd t(ay−xb−d) part; sign of n1 alone is not needed. Directed tilted original Haar moments, N20 uniform absolute tail <1.622e−16, and direct moment-functional interpolation weights on measured rows produce raw interval [−2.715923859,−1.214955793]e−7 after all harmonics. Direct native input contribution radius <7.504841e−8, inverse correction <1.096e−15. The same physical unmarked denominator is positive and <1658.539, so the normalized 196-block marker is uniformly <−7.32545e−11 at the centre exterior. Adding only both verified c-odd blocks gives genuine 416/710 partial result [1.291455364,1.462331482]e−6 raw, normalized >7.78670e−10.

## Same actual ambient outside box: weighted projections, not fictitious polynomial

Let all 5180 other native raw links vary with quaternion chord ≤2^-50 about their actual original centred raw values, uniformly. Keep the exact central physical Wilson factor as a reference measure on the four active spheres for each outside field. Absorb genuine outside-dependent exp(−beta Delta_W) into the new raw signed Pf/cofactor mark, then define the four real linear projections on this weighted mark; their sum equals the original weighted mark. Do not assume the bare 710-polynomial closes away from the centre.

At fixed noncentral w axis and nonzero q_perp, use e2 along q_perp and e3=e1×e2. Axis mirror A is rotation by pi about e2 of q,s (a,b,d negate, c unchanged); c mirror C reverses the s_e2 coordinate, preserving d. These are commuting involutions of actual branch inputs and reduce exactly to the old measured parity operations at the centre. q/s/w null axes occur on Haar-null sets. For each new weighted projection compare pointwise with the old projected physical raw mark, integrating r by the same independent old reference tilt after the outside density ratio. The genuine weight ratio exp(−beta Delta_W) Pfnew/Pfold stays in [1−R,1/(1−R)] by the original active-face count and full-support D cap57, valid before branch projection. Source and resolvent perturbation directly use original spatial clover and true Wilson AP operator. Combined with the exact central |mark|≤1/20 and physical unmarked denominator cap, one projected numerator changes <1.347622e−8 uniformly. The 3-projection sum is I−Π00, with coefficients (3,−1,−1,−1)/4 in {I,A,C,AC}, L1=3/2, not three separate worst errors. Both new numerators use the real locally perturbed unmarked same-fibre denominator, still strictly positive and <1658.539. Thus throughout this matched full outer box the weighted negative 196-projection remains normalized <−6.51292e−11. The three known weighted projections together remain normalized >7.66482e−10, before or after actual integration of this box, but the missing Π00 may dominate. Global thermal sign unproved.

## Cold replay paths

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B -W error allw-block01.py ../e07_screw_lowN_true_shared_face/native.py ../legacy >allw-block01.jsonl
python -B -W error allw-block01-join.py >allw-block01-result.json
python -B -W error allw-block01-integrate.py >allw-block01-integrate.json
python -B -W error allw-block01-box.py >allw-block01-box.json
```
The saved raw rows can be replayed from second command, and the strict normalized parity box from fourth. Existing verified old measurements and input digests are checked. No GPU or Git.
