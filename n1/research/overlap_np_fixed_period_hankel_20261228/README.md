# Original fixed-period neutral Hankel certificate (research-only)

OpenAI Codex · 28 December 2026 UTC. This packet proves a new positive spectral/moment inequality for the actual original uncentered, fixed physical neutral field and a stronger version directly on the original fixed-period cutoff-limit reflection-positive functional. It supplies a finite same-source sign certificate if actual measured separated moments are provided. It does not evaluate those moments, prove a condensate or flat nonperturbative correction, or change any score.

## Files and replay

- `original_fixed_period_hankel.md`: original smooth slab operator and exact uncentered mean restoration; separated moment identity; three-moment Hankel sign criterion; higher odd/even moment estimator; stronger fixed-period RP proof via nonnegative univariate polynomial sums of squares.
- `check_hankel_and_higher_moment.js`: portable deterministic BigInt rational/geometry checker. Run:

      node check_hankel_and_higher_moment.js

  Expected output:

      PASS 5399 exact rational/geometry fixtures; no measured lattice moments.

The checker verifies the binomial polynomial identity, pointwise maximum/tail bounds, moment covariance interval and sign test, higher moment expectation inequality, and reflected consecutive slab geometry. These are algebraic fixtures, not numerical lattice moments or a convergence certificate.

## Main exact formulas

For the actual prescribed Hermitian even physical field and fixed smooth slab profile, write \(M_{k,d}\) for its original uncentered k-point value on consecutive disjoint time translates. The fixed-period matrices \((M_{i+j,d})\) are PSD by the original cutoff-limit reflection positivity at a common grid link plane, for all fixed finite orders that fit the strict half. \(M_{0,d}=1\), \(M_{1,d}=\mu_d(v)\) is the original fixed physical primitive mean. For \(M_{4,d}>0\),

\[
 \left|\mu_d-\frac{M_{2,d}M_{3,d}}{M_{4,d}}\right|
 \le \frac{\sqrt{(M_{4,d}-M_{2,d}^2)(M_{2,d}M_{4,d}-M_{3,d}^2)}}{M_{4,d}}.
\]

If \(M_{3,d}^2>M_{2,d}(M_{4,d}-M_{2,d}^2)\), the sign of the actual mean is the sign of \(M_{3,d}\). No spectrum gap, finite-volume Hamiltonian, or numerical operator norm is assumed. If \(M_{4,d}=0\), positivity forces \(\mu_d=0\). The higher-moment binomial bound allows refinement without measuring the one-point directly. Uniform certified sign intervals along the selected periods would then transfer to the actual physical four-space mean, in the original cutoff-first order. No such measured intervals are supplied.

## Immutable primary pins

All source paths below are in `n1/research/overlap_adjoint_20261205/` in the original repository. Exact primary blob hashes and declared input commits:

| Primary file | Blob | Statement used |
|---|---|---|
| overlap_schedule_operators_dec26.md | 5fdc4007b02847b5bae766d53876d553a19fee4e | §1 exact OS domain/translation semantics; §3 slab map before Proposition2, (18)–(19) boundedness and adjoint; Lemma1 (17) |
| overlap_schedule_reflection_dec26.md | beb174559c379ad9e4ffc9b8e89671e49aeee1ba | §1 fixed selected period, reflection plane (k+1/2)a0, other plane half a period away, Claim(1) limiting PSD |
| overlap_schedule_limits_dec26.md | 6cb1cb6755310124994ad9b99596bf95b2c66336 | §1 actual joint cutoff limits; §2(1) fixed-period retained-source comparison |
| overlap_schedule_translations_dec26.md | 5f988c639db34254db83b538ce41e709b3d2a66e | (1),(2)–(5),(10), §4(8),(9) original scalar correction, microscopic/grid covariance, RP |
| overlap_schedule_products_dec26.md | 6e9b4c707fe61b3e652d119cd70eb058fc749b41 | §2(3), §4 original singleton scalar removal and exact product on separated supports |

Operators declares input main **eb2a81264ab93037393f313f37a5b88426ff5632**; Reflection/Limits/Translations/Products declare **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**. Inherit the cited primary hypotheses and selected Common family. The underlying November manuscript is commit **6ca21d98b4022263fd7f2a3de5b5913b8495ee02**, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, in `yang-mills-group/OpenAI-informal-20261115`.

The prior zero-mode assay and fixed-period retained-source criterion are the merged research-only #1174, merge **099b60a8552f05b6741ddae4538ebc90348ce12e**, author head **0de852140353d6deb83fcb3457c6c24a354bf1d6**, files `n1/research/overlap_np_fixed_physical_assay_20261228/zero_mode_retained_assay.md` and `terminal_pressure_and_gram.md`. This packet refines those criteria without altering their physical field or primary source prescription.

## Independent narrow review

Independent reviewer (944scope), 28 December 2026 UTC, ACCEPT:

1. Original Operators Proposition2 centered map on actual compensated dim6 field coordinate; uncentered restoration is \(\mu e^{-\varepsilon H}\), not \(\mu I\). Real reflection-even profile and actual full-field Hermitian combination give bounded self-adjoint extension, exact consecutive original separated moments on the existing OS domain. No point or sharp-time form product required.
2. Exact polynomial maximum/tail and Hankel three-moment interval/sign test. No numerical operator bound needed for the finite measured higher-moment criterion.
3. After reading primary Reflection §1 and Limits theorem, the fixed-period cutoff-limit RP geometry uses plane q=a0/2 and spacing ε=1/2, a0-grid multiple; d>2(nε+a0) keeps every word in the strict half. Reflection reverses the actual even Hermitian fields, and grid translation gives the exact consecutive list. All original scalar corrections remain, and separated mixed translation corrections vanish. No assertion of arbitrary finite-N RP.
4. Global nonnegative real univariate polynomials of degree 2m+2 factor into sums of two real squares of degree≤m+1, so fixed-period H_{m+1,d} directly implies the same estimator bound without a finite-volume Hamiltonian or a moment-problem extension. Uniform signs only on the actual selected period sequence. No measured interval or VEV claim.

## Exact staged bytes (SHA-256)

| File | Bytes | SHA-256 |
|---|---:|---|
| original_fixed_period_hankel.md | 22011 | 34b7f4320f465116c3a40e9e20aac7f573887536bc5c34d3adcc2a95bc683f48 |
| check_hankel_and_higher_moment.js | 2966 | 42d932f494dba05b59b2d7a2ddb2e78ccbe2a648f98a2e664a16c70241a79976 |

No changed grade.