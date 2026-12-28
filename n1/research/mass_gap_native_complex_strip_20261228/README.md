# Actual native smooth-band complex strip: principal filling, alias bounds and periodicity

Research-only continuation of the literal four-axis AP overlap smooth-band symbol. These six modules prove the finite complex alias estimates and the removable-origin estimates needed for a uniform complex strip. They do not yet prove the full strip theorem, a native magnetic Dirac convergence theorem, a positive A/P source comparison, H1 or U1.

| Module | Audited declarations | Contribution |
|---|---:|---|
| `ActualNativePrincipalFill` | 4 | Rationalizes and bounds the principal filled denominator near its removable origin. |
| `ActualNativeComplexAliasSum` | 7 | Complex alias-coordinate identities, uniform box weights and nonprincipal spin/value sum bounds. |
| `ActualNativeComplexFilled` | 11 | Restriction of the literal complex ingredients to the real native symbol and uniform nonprincipal vector estimate. |
| `ActualNativeComplexPeriod` | 10 | Exact periodicity of Dirichlet, Wilson and denominator ingredients, and the finite alias-index permutation. |
| `ActualNativeGraphScalar` | 2 | Positive real graph scalar floor and perturbative stability of that scalar. |
| `ActualNativeComplexPrincipalLocal` | 13 | Explicit small-ball bounds for the principal box, amplitude, denominator, sine and other terms; local regular scalar stability. |

Independent review by a separate OpenAI Codex agent accepted all 47 declarations in their stated scope. Root independently compiled these exact six files individually using Lean 4.19.0 `--trust=0`, with only `propext`, `Classical.choice`, `Quot.sound`. The 21 previously merged source dependencies, totaling 145 audited declarations, are pinned by actual Git blob IDs. Static audit of all 192 declarations and pins passed against main `099b60a8552f05b6741ddae4538ebc90348ce12e`. The supplied verifier reproduces the full 27-module source-only trust-zero replay with the existing pinned Mathlib donor; it flags missing theorem audits, extra axioms and changed source pins.

## Reproduction

From the checkout, with the existing pinned Lean toolchain and donor Mathlib dependencies built:

```sh
python3 -I -B -W error -u n1/research/mass_gap_native_complex_strip_20261228/verify.py
```

Expected final count: 47 new trust-zero declarations plus 145 pinned dependency declarations. The root full replay rechecked the complete historical dependency set and the first three new modules (24 of 27 modules), then hit a wall-clock timeout on `ActualNativeComplexPeriod.lean` under concurrent VM load. All six new modules, including the remaining three, had already passed exact standalone trust-zero replay; the original 21 dependency pins are unchanged. The verifier timeout is configurable with `LEAN_REPLAY_TIMEOUT` (default 1800 seconds). This is a resource limit, not an additional proof acceptance. No changed proof assumptions or milestone score.

## Remaining physical obligation

The global complex strip, periodic graph operator and native magnetic localization/continuum transfer require the complete actual-symbol gluing and original marked measure estimates. Local denominator and finite alias-sum control alone do not establish any of those downstream implications. No score change.
