# Complete native E07 G4 four-link integration (710/710)

This completes the local physical picture for original N=6 AP odd screw, beta8, exact bare mass −1/5184; actual q,s,r and temporal fourth w share the original Wilson action. **All four active SU2 spheres are fully integrated.** No independent full thermal sign or score claim, no Git, no GPU, no chain.

## Final 294 c-even/axis-even coefficient block

The final block uses the exact 98×98 c-even/axis-even dyadic spatial interpolation and exact native w weights (1,z²,z⁴). Data totals, counted as physical angle/site rows: 98 original measured midpoint intervals at z=0, where the axis-odd part is exactly zero from w→−w adjoint invariance and global conjugacy; 98 exact directed z=1 transports of the actual original 70-node certificate (global color invariant qvec·svec=ab±|c|); 54 genuine archived physical branch quartets reprojected rather than fitted (8 bank,13 block11,9 block10,24 block01); 64 newly acquired verified native angle/sites, 256 raw branches with exact original degree-five r cubature. First two anchor angles are distinguished explicitly from genuinely new rows. Only one unique new raw acquisition executed by this task. All proper archived midpoint/pole positions with actual branch counterparts overlap by directed intersection.

Ten new rational q/s sites outside all training with both new withheld angular directions (z=7/25,−8/17) give 20/20 independent heldout interval intersections. No previously archived training/validation branch is reused as new heldout. Maximum coefficient radius <1.302868e−8. Max absolute held-out midpoint error <8.03e−19; corresponding individually propagated error ≤1.812082e−12. The exact stored inverse residual and true source pins are checked.

## All 710 native coefficients and all physical harmonics

The same finite conditional Haar machinery as previous blocks expands the literal shared Wilson argument u_face = z(xy+ab+c)+t(ay−xb−d). Actual q/s axis moments, twisted relative azimuth, and r32 and w40 Haar tilts remain. For this c-even/axis-even block all surviving c and d total exponents are even and the residual sine-power of w is even; the isolated n0 scalar contraction independently overlaps the full direct code. Direct sector weights compose exact finite N20 character functionals with the exact stored angular and spatial inverse *before* measured inputs. Explicit inverse residual is paid. The whole all-harmonic final-block raw interval is [1.6898524925,7.9919852480]e−6; N20 higher-harmonic contribution abs <1.444e−16. Adding the three earlier complete 416 intervals under the exact same q24,s40,r32,w40 reference gives [2.9813078572,9.4543167298]e−6 for **unprojected full G4**, both bounds strict safely rounded. The full sum retains the actual quantified negative equatorial contribution; it is not an assertion of all-angle positivity.

The true same-physical denominator now has both endpoints: 1204.54809505 < D < 1365.86382103. In the actual color-scalar 16×16 spin port compressed Gram K* K, directed row sum proves ||K48||2<.214913, hence ||Delta K||<.429827 at any actual native gauge active inputs. Trace-log lower, Frobenius-AMGM upper, and fully integrated exact bare q/s/w transverse-character moments plus independent true r32 moments bound original same-law Pf average. The resulting original complete normalized frozen fibre interval is [2.1827270123,7.8488495135]e−9. This denominator proof does not assign independent denominators to parity blocks.

## Every spectator in the matched outside box, and scope limit

Keep all 5180 actual omitted SU2 raw link chords ≤2^-50 (same original box). Transport the complete **unprojected identity** original mark; no assumption that a polynomial or c/axis symmetry survives there. True physical Wilson/Pf density ratio lies in [1−R,1/(1−R)] by certified full-support cap57 and original plaquette incidence. The original spatial clover Frobenius variation plus actual AP Hamiltonian resolvent yields direct uniform raw marked error ≤1.109813e−8 using the tightened old same-law denominator. Perturbed same-law denominator bounds multiply by the same exact density ratio. Full true normalized G4 is therefore in [2.1746016600,7.8580630308]e−9 **throughout this matched positive ambient box**, hence also under its actual restricted normalized physical integral. For the true full-signed-Z patch contribution, the raw all-w Wilson constant is exp(−336), from 8·24 plus tilts 24+40+32+40 and shared face 8. Each normalized S³ tilt denominator Z_t exceeds exp(t/2)/20 by q0∈[1/2,3/4], where scalar Haar density is at least (7/11)/2. Hence their product exceeds exp(40) since exp(28)>2^28>20^4, and the effective normalized-tilt prefactor exceeds exp(−296). The prior positive original full signed Z_s then gives a very small rigorously positive local box contribution >10^-252804 relative to the true full Z_s. No bound is proved for competing spectator fields outside this box, so *global* thermal G4 sign remains open.

## Cold source commands and short deterministic replay

From this directory and unchanged sibling source, with `export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`:
```sh
python -B -W error allw-block00.py ../e07_screw_lowN_true_shared_face/native.py ../legacy >allw-block00.jsonl
python -B -W error allw-block00-join.py >allw-block00-result.json
python -B -W error allw-block00-integrate.py >allw-block00-integrate.json
python -B -W error allw-den-range.py ../e07_screw_lowN_true_shared_face/native.py ../legacy >allw-den-range.json
python -B -W error allw-full-box.py >allw-full-box.json
```
The first command is the one recorded native raw acquisition; ordinary independent numerical verification should **start from the saved raw rows** to avoid republishing/rerunning the unique acquisition. No Git was invoked here.
