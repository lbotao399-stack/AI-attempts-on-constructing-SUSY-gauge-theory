# R159 replay and scope receipt

D06 Issue #300 (Renko6626) / evidence PR #303, original Wilson–Majorana, fixed scientific parent b97d40db652a8e0e1ecdb2262f6753c200f3a1cb, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Latest main observed e0db2ff6877dbcad0645d7fe72ad54e410580f7c. Native Dot root and two separately assigned native workers only. Checked live ownership and coordination documents; 212 locally used branch inputs matched exact Git blob identities in the parent tree. R159 confines the new evidence to the D06 scope plus the one generated research index count.

Analytic author/review separation: selector proof by angular159; off-diagonal normalized jet/sector proof by jet159; E14 combined log-score and nearby affine laws by root. [Distinct root source/selector review](source_selector_cross_review159.md) independently checks complete two-slot normalization/sign (earlier draft corrected), actual compensated-band matching, W-odd boundary cancellation, relative complex pencil, actual unclipped jet, and fit to R154/R157. [Distinct affine E14 review](affine_e14_score_cross_review159.md) by angular159, also independently checked by jet159 in §7. The reviews are AI mathematical checks, not external refereeing. No body/headline grade or status changed.

From the same audit environment replayed at Lean **4.36.0** with pinned mathlib:
```text
lake env lean -t0 -DwarningAsError=true <absolute-path>/AffineE14Score159.lean
lake env lean -t0 -DwarningAsError=true <absolute-path>/ScalarHeatJets159.lean
lake env lean -t0 -DwarningAsError=true <absolute-path>/SelectorWard159.lean
```
Exit 0 for all; respectively 6, 8 and 7 declarations. Axioms only subsets of propext, Classical.choice, Quot.sound; no sorryAx. Finite guard modules correspond to exact incidence/score algebra, shifted-grid interpolation/budget and selector/contact algebra, not a formalization of the gauge measure, the relative resolvent theorem or the cutoff limit.

Isolated exact native Python (D is the pinned D06 proof input directory at the parent; S is the immutable E14 source document named in the score proof):
```text
python3 -I -B verify_affine_e14_score159.py D D S
python3 -I -B verify_selector_ward159.py D
python3 -I -B verify_scalar_heat_jets159.py D D affine_e14_score159.md
```
All exit 0. Affine: 6 immutable input pins, 90 exact compact weighted integration identities, 54 wrong-sign controls, 324 four-dimensional shift incidence checks. Selector: 5 pins, 5 exact diagonal/two-slot identities, 20623 grid point sums, 13589 swap checks, 32768 modular endpoint signs, 180 nonzero pair controls; omitted boundary and omitted-symmetry controls nonzero. Jet: 6 exact pins, 1829 first- and 5047 second-order interpolation moments, 636 shifted-grid cyclic Fourier identities and 3 rational exponent budgets. The finite test at the compact integration sign is an exact Laurent fixture, not a physical Monte Carlo experiment.

Outcome: the complete physical smooth-band selector/covariance-to-native matching error is paid, including bounded sharp-ball/annulus smoothing. The actual unit-profile scalar/E14 heat jets are paid separately at first and second order on smooth radial H4 selectors. The literal whole-torus physical E14 profile has coefficient norm of order N³; the signed resonant response of its moving conditioning and actual mass-bond contacts remains open, alongside the parent physical H4 contrast. See next159.md.
