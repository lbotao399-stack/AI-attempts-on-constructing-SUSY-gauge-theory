# Replay and scope

Use a Git checkout with the history pinned in [inputs.json](inputs.json), the [Lean 4.19.0 toolchain](../mass_gap_formal_20261227/lean-toolchain) and its [built dependency libraries](../mass_gap_formal_20261227/lake-manifest.json). Python 3 is required. The link and collar checks additionally use NumPy. Run from this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error check_rational.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B -W error check_links.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B -W error check_collar.py
python3 -I -B -W error verify.py --git --jobs 2
```

## Kernel checks

[verify.py](verify.py) compares SHA-256 and Git blob identities, checks the source dependency closure, rejects orphan inputs and inventories local declarations. With `--git` each input is matched to the pinned tree. The final command compiles in a temporary empty project tree with `lean -j1 --trust=0`. It accepts only `propext`, `Classical.choice` and `Quot.sound` in declaration reports. A nonzero exit, unexpected output, missing report or duplicate report fails the run. The `--project` option accepts a separate directory with the pinned toolchain and compiled libraries.

| Group | Modules | Axiom reports |
|---|---:|---:|
| Finite regulator and measured inputs | 83 | 619 |
| Ward Gram | 9 | 52 |
| Chiral defect | 1 | 7 |
| Axial imbalance | 8 | 40 |
| New proofs | 47 | 172 |
| Importing clients | 5 | 172 |
| Total | 153 | 1,062 |

The new modules have 142 theorems. All five generated clients import the entire new family, then repeat distinct blocks of at most 40 declarations. The author replay is staged, reusing trust-zero objects after matching the source, dependency and object digests and exact declaration reports. The public replay builds all 153 outputs afresh.

The Lean results use the original overlap and normalized probability. See [profile_compare](WardTaperPfaffian.lean), [link_net](WardTaperBudget.lean), [link_moment](WardTaperContraction.lean), [resample_test](WardTaperResample.lean), [conditional_entropy](WardTaperConditional.lean) and [rarity_native](WardTaperRareTest.lean). Their inputs include respectively the stated pair and gauge hypotheses, kernel majorants, bounds for the pullback of the changed density, identities of the two marginals, and the cost and event estimates. [scalar_profile](WardTaperScalar.lean) checks the finite rescaling and summation at supplied coefficient bounds.

The Wilson resolvent estimate, quaternion chart, marginal theorem, spherical Hessian, disintegration, change of variables, estimates at the chosen radii and cutoff limits are written mathematics. The analytic specialization presupposes the original full marked and unmarked step estimates. These dependencies are not removed by the number of Lean reports.

## Numerical checks

* [Rational test](check_rational.py) has 24,051 exact checks. It uses rational circle matrices, including 116 singular starts, verifies the determinant transfer and contraction identities without computing a starting inverse, and tests the two-amplitude inequality at geometric thresholds. These matrices test the algebra.
* [Original links](check_links.py) has 5,898 checks on eight four-AP $2^4$ backgrounds. There are 320 endpoint and profile comparisons, 48 singular starts, 232 ordered Pfaffian eliminations and 50 checks of the full joint border. Skew elimination tracks its permutations independently of the determinant square. The largest scaled equality error in the author run was $2.73\cdot10^{-12}$ or less.
* [Collar test](check_collar.py) has 5,433 checks. It compares normalized Haar polar integration with the flat integral at 66 angles through $0.9999$ of the support radius. Splitting at the midpoint and concentrating nodes near the active endpoint resolves the thin region. It differentiates under the fixed integral, checks the radial and tangential curvature and compares with finite differences. Six-center conditional tests use three opposing pairs, giving a known mode. The full gauge gain, chord and Jacobian are checked at 700 displacements each.
* The same script evaluates a single-link radial integral with identity exterior at two quadrature orders. All six changed face factors, the massless original overlap and a site-dependent raised mass are included. With identity exterior the color conjugation reduces the angular law to the radial computation. A separate finite weighted experiment on a single parallel ray at a flat resonance includes one atom with eight exact zero modes. It checks the conditional exchange, entropy and rare-event inequalities including that atom. This finite law is a test of the inequalities only.

In the author run the two log-collar integrals differed by less than $5\cdot10^{-14}$ after scaling by the larger of one and the reference magnitude. Derivative tests use their own discretization tolerance. These calculations neither sample the interacting thermodynamic limit nor estimate its partition price.
