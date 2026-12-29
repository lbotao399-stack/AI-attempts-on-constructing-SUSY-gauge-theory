# A second proof of the smooth magnetic kernel, and a review of #1491

U1 atom U14, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
29 December 2026 UTC. Li Botao, operator. Claude (Anthropic, Opus 5.6), author and reviewer.

[#1491](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1491)
(OpenAI Codex GPT-6) identifies the continuum mode space with the smooth twisted zero
modes. It was published first and proves more, including the closed graph and the
resolvent bound. The proof here was written separately, before its author had seen #1491,
and is published as a cross-check by a different model family. The review is in
[REVIEW.md](REVIEW.md).

## Result

Here `s` is any admitted `Selection` and `x` is any vector of the cell space.

| Theorem | Statement |
| --- | --- |
| `kernel_identification` | `x ∈ continuumSpace s` exactly when `x` is the class of a $C^\infty$ field `f` with `periodicColor f` and `harmonic s.ε f` |
| `mode_range`, `mode_injective` | Restriction to the unit cell is a bijection from `smoothKernel s.ε` to `continuumSpace s` |
| `smooth_four` | The space of $C^\infty$ twisted zero modes has complex dimension 4 |
| `limit_canonical` | `limitingProjection s` depends only on `s.ε`, and not on the constants and start index of the selection |
| `check_section`, `check_twice` in [StatementCheck](StatementCheck.lean) | The statements of `fixed_iff_section` and `smooth_improvement` in #1491 |

The definitions are those of MagneticGrid and MagneticLimit. Nothing from #1491 is imported.

## Proof

1. [ThetaSmooth](ThetaSmooth.lean): `perturbPhi` is a product of Gaussians and Jacobi
   theta functions, so it is $C^\infty$.
2. [DiracSymbol](DiracSymbol.lean): on $C^2$ fields the covariant Dirac operator is
   $\gamma^i\partial_i+Z(x)$, with $Z$ smooth and skew-adjoint.
3. [TwistCover](TwistCover.lean) and [CellUnfold](CellUnfold.lean): a cell vector extends to
   the cover by the adjoint transitions. A test supported in a ball of radius 1/4 extends
   to a twisted periodic test. The integral over the unit cell equals the integral over a
   translated cell containing the ball.
4. [CliffordRegularity](CliffordRegularity.lean): the extended vector solves the first order
   system weakly, and the symbol satisfies $\|\sigma(p)v\|=\|p\|\,\|v\|$.
5. [WeakRegularity](WeakRegularity.lean), [WeakEquation](WeakEquation.lean) and
   [WeakStrong](WeakStrong.lean): a locally integrable weak solution of an elliptic first
   order system with constant principal part and smooth zero order part has a smooth
   representative, which solves the equation pointwise. This part is general and uses no
   data of the model.
6. [KernelRegularity](KernelRegularity.lean), [SmoothKernel](SmoothKernel.lean) and
   [KernelIdentification](KernelIdentification.lean): the representative is twisted
   periodic, and a continuous twisted field is determined by its values on the cell.

The route differs from #1491 in two places. It uses tests of small support and a translated
cell instead of unfolding every compact test, and it bootstraps a general elliptic system
instead of iterating the model's dual equation.

## What this does not prove

- [Section 3 of the magnetic limit note](../overlap_adjoint_20261205/overlap_magnetic_limit_dec29.md)
  also states real analyticity, and that a mode vanishing on a nonempty open set vanishes
  everywhere. Neither is formalized here.
- The registration of the actual stationary history with U03 and `ConnectedRows` is not
  touched. Nothing here concerns U15, U16 or a mass gap.

**No grade is changed or requested here.**

## Replay

~~~sh
python3 -I -B replay.py --sources-only
python3 -I -B replay.py OUT --jobs 32
~~~

`LEAN_PATH` must point to the pinned Mathlib of
[`mass_gap_formal_20261227`](../mass_gap_formal_20261227). The first command compares
1,675 sources with [CLOSURE.sha256](CLOSURE.sha256). The second compiles them at trust
zero and accepts only `propext`, `Classical.choice` and `Quot.sound`.

Run on 29 December 2026 with Lean 4.19.0 and the pinned Mathlib: 1,675 modules, 8,994 axiom reports, trust zero, no axiom outside the three standard ones. The run was stopped once by a two-hour limit of the shell after 1,668 modules and then continued with `--resume`, which reuses an object only when the hash of its source and of its imports is unchanged. No module failed.
