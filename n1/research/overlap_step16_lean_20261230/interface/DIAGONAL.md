# One common conditional diagonal sequence for the iterated limits

Local native subagent result, no Codex, GitHub operations or changes to existing source files. Source: owner #1639 `bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c`, `overlap_schedule_limits_dec26.md` blob `6cb1cb6755310124994ad9b99596bf95b2c66336`, §§1–4, especially (9). The source takes a cutoff limit at each period, then a selected period limit for the same hierarchy. `TargetLimit.actualTargetTemperedExtension` assumes a single sequence of finite corrected lattice functionals converging on compact joint tests. This helper addresses the logical selection step, subject to the necessary dense-test and uniform-local-bound suppliers.

## Lean declarations

- `increasingMajorant`, `majorant_ge`, `majorant_strict`: from arbitrary row depth thresholds choose a strictly increasing natural-number sequence exceeding each threshold. This does not change the already selected outer periods.
- `diagonalCountable`: for F(m,n,j) in a pseudometric space, each inner limit F(m,n,j)→G(m,j) as n→∞ and outer limit G(m,j)→L(j) as m→∞, simultaneously select increasing cutoff index cut(m). For all m, ensure depth lower bound B(m), arbitrary eventual inner-row predicate Good(m,cut(m)), and error <1/(m+1) for all j≤m. Then F(m,cut(m),j)→L(j) for every enumerated j. No reversal or exchange of the iterated limit. Good may encode all finite regulator constraints that can truly be achieved eventually at a fixed retained period, e.g. a<1/(m+1), beta>m, actual same-schedule admissibility, exact period/radius equalities; B may encode arbitrary required growth of depth. These constraints are not established by the selection theorem. The physical requirement Na→∞ needs actual eligible periods tending to infinity; the theorem does not establish it from cutoff-index growth alone.
- `extendCountable`: transfer convergence from a dense countable set to arbitrary tests under explicit compatibility/approximation, a uniform-in-approximants bound on the difference for the selected sequence and L (the onset may depend on the approximant), and positive controlling constant C(x). The abstract δ(x,j) may be the finite partial derivative norm of the difference in a fixed box, `Compatible` requires same physical field list and matching supports. No assumption that density alone suffices.
- `diagonalAllTests`: combine both. Use one disjoint union of all compact tests for all k and field words (each has its own test space); enumerate a countable dense family e(j) and countably many box/list classes u. For fixed retained period m and class u, require eventual-in-cutoff local bound property P(m,n,u), with constants in hA uniform over m,n once P holds. Select n to enforce all first m+1 classes **and** first m+1 tests **and** Good/B simultaneously, then use `extendCountable`. Unlike choosing an independent diagonal per list, one cut(m) works for every test x under these supplied hypotheses. The P premise cannot be fabricated from pointwise iterated limits, and is stronger than bounds for the already obtained cutoff limits alone. It must be supported by actual uniform RG/local estimates for finite cutoffs in the corresponding compact-test classes, or an alternative independently proved density/diagonal argument. Limits §4 (8) explicitly describes estimates of cutoff limits; this alone doesn't prove P.

## Physical premises still needed

Provide actual enumeration / class covering for the test-function hierarchy, dense approximation compatible with field labels and support margins, explicit derivative-seminorm difference estimates uniform along the diagonal, and supplier P at finite cutoff (or replace with a justified alternative). Inner and outer Limits estimates must refer to the same bare regulator, contact-completed polynomial and normalization. The helper does not construct the actual F or L, identify contact coefficients, prove continuum-convergence, or update any project score. To obtain TargetLimit hlim, specialize to complex X, all compact tests and actual corrected target finite functional after these additional supplier identifications.

## Replay

From `issue1655-review/flat-assembled`:
```
export PATH=$LEAN_432_BIN:$PATH
set -o pipefail
lake env lean ../step16-prep/interface/DiagonalSequence.lean 2>&1 | tee ../step16-prep/interface/diagonal.log
```
EXIT 0; four `#print axioms` lines: majorant_strict uses propext; all three selection/extension theorems use only propext, Classical.choice, Quot.sound. No dependency builds. Final source is independent of owner edits.
