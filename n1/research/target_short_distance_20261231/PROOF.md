# Proof guide

All our declarations live in `TargetReconstruction.ShortTest`. Start with
the [two clauses](TargetShortDistance/Clauses.lean) of the pinned
`ShortDistance`. The three proofs below produce those clauses by ordinary
Lean terms, so their outputs have the upstream type.

## Reflected words and test windows

[Layout](TargetShortDistance/Layout.lean) fixes a probability bump at
time −1 and its conjugate time reflection. The four other bumps have
centres at times 3, 2, 1 and 0. Their radii are at most `1/(p+4)`.
All supports are compact and ordered. [Pack](TargetShortDistance/Pack.lean)
shrinks them by the positive scale `r n`, with no amplitude factor.
For a word whose times are bounded above by `R r n`, take its adjoint,
reflect, reverse, translate by `(2R+1+k) r n` and prepend the result to
the original word. [Double](TargetShortDistance/Double.lean) proves
the order and the exact `Doubled` condition. The bounds use `R = 2` for
bilinears and `R = 4` for strengths.

In the [smeared comparison](TargetShortDistance/Witness.lean), the
bilinear calculation first takes `n` to infinity for each fixed `k`.
For the fermionic composite it suffices that the real part of the
reflected reading eventually be at most `‖a‖² + E k + ε` for every
positive `ε`, with `E k → 0`. See [Scales](TargetShortDistance/Scales.lean).
This proves the upper bound in `Settles` at any requested accuracy.

## The logarithm and the two chiral labels

Use [Running](TargetShortDistance/Running.lean) and
[Recover](TargetShortDistance/Recover.lean). Write `L = log(1/r)` and
normalize the right basis (true, false) by `r⁻¹ β C`. Normalize the left
basis (false, true) by its complex conjugate. The row
`v = (β/L)⁻¹ (C⁻¹)₀·` recovers the first right label times `L/r`,
and the conjugate row recovers the first left label with the same real
factor. The assumed limit `β/L → 3/π²` and the invertible limit of `C`
give eventual invertibility and a nonzero limiting row.

[Smear](TargetShortDistance/Smear.lean) gives multilinearity from the
smooth correlation on separated supports. [Physical](TargetShortDistance/Physical.lean)
proves both contraction identities for the actual normalized labels,
including moving the two real factors to the first insertion.
For a pair index `u = (i,j)` put `dᵤ = conj(vᵢ) vⱼ`. The reflected
four-point order is `star W, star U, U, W`. Its contraction uses
`conj(dᵤ) dₜ` with **all sixteen** entries. A separated limit
`conj(Aᵤ) Aₜ` therefore gives the squared norm of the contracted mean.

[Chiral](TargetShortDistance/Chiral.lean) expands the two matrices built
from `chargeConj` and `gammaFive`. Both exchange signs and the three
colors enter [ChargeWick](TargetShortDistance/ChargeWick.lean).
For real nonzero propagator coefficient `c` the reflected axial matrix
is `12 (c/8)² I`. [PlaneRank](TargetShortDistance/PlaneRank.lean)
proves strict positivity and then nonvanishing of the smeared contraction
for all sufficiently narrow windows. This step does not assume a
preferred eigenvector for the mixing.

## A fermionic composite

[AxisSpace](TargetShortDistance/AxisSpace.lean) uses the magnetic kernel
`b (1 − 2(Δ₀² + Δ₁²)/‖Δ‖²)/‖Δ‖⁴`. [Spin](TargetShortDistance/Spin.lean)
contracts `c ∑μ Δμ γμ (−chargeConj) / ‖Δ‖⁴` with `(1,0,0,1)` on both
sides. The positive-time laws are `b/t⁴` and `2c/t³`.
[Fermions](TargetShortDistance/Fermions.lean) gives the corresponding
row of a scale-dependent strength matrix. This auxiliary matrix acts
only on fermionic labels. It is distinct from the cutoff renormalization
matrix in the lattice limit.

[WickPoint](TargetShortDistance/WickPoint.lean) identifies the signed
prediction built from the six pairs. The free color formula in
[#2080](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2dd58d6a1e96f835ad6b7f76188d7284cd9dc1f9/n1/research/post100_actual_physical_source99_20261230/Step22FreeColorKernel.lean#L114-L125)
gives defect `(65/576) b² (2c)²` at the four centres.
[WickNear](TargetShortDistance/WickNear.lean) then proves nonvanishing
after smearing all seven readings with the same family of bumps. The
bilinear and strength proofs may select different fixed widths.

## Two other ways to supply the estimates

1. [Ordinary and crossed kernels](TargetWindowComparison/Estimate.lean).
   On a closed ball of radius 1/4 in the product sup norm, compare
   `r^(4m) Gₘ(r x)` with the free kernel for each ordinary word. For
   reflected words use both sets of variables and the reversed reflected
   translate, comparing to `conj(K(head)) L(tail)`. The power is the
   Jacobian in [Zoom](TargetWindowComparison/Zoom.lean).
   [Split](TargetWindowComparison/Split.lean) and
   [TensorNear](TargetWindowComparison/TensorNear.lean) implement the
   measure change and product factorization. Probability mass one
   transfers the uniform errors to the readings. There are four means
   and sixteen reflected comparisons for the bilinears, seven means
   and seven reflected comparisons for the strength labels, including
   one eight-point test. This method does not need a fixed-distance
   limit for every distance.
2. [Finite lattice readings](TargetWindowComparison/Lattice.lean).
   For labels `xᵢ`, sum over all assignments `l` of `Paper.Field` at
   the insertions. The weight is `(∏ᵢ xᵢ(lᵢ))/(∏ᵢ timeFactor(lᵢ))`.
   The scalar reading uses the original lattice correlation with the
   tensor product test. [Source](TargetWindowComparison/Source.lean)
   proves that this test is time ordered and that the phases cancel.
   [Read](TargetWindowComparison/Read.lean) identifies the inner limit
   at each fixed decreasing word. For the doubles, the quantifiers
   for each accuracy are eventually distance, eventually test scale,
   eventually period, eventually cutoff. Each threshold may depend on
   earlier indices. The ordinary readings omit the distance. No
   interchange of limits or uniform diagonal in the lattice parameters
   is assumed. [FiniteLimits](TargetWindowComparison/FiniteLimits.lean)
   and [FiniteOdd](TargetWindowComparison/FiniteOdd.lean) recover the
   two clauses. The finite estimates alone concern selected tensors.
   They cannot replace the full lattice limit on all ordered tests.

## Diagnostics

With the frozen inputs and Lean 4.32.0 the unmodified
[Paper.TargetTests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/formal/overlay/Paper/TargetTests.lean)
emitted 108 internal simplifier diagnostics about `Lean.Expr.appArg!` or
`Lean.Expr.appFn!` expecting an application. They occurred in
`sigma_adjoint` and `test_energy` (72 and 36 respectively).
The stock compiler returned zero. Turning on `LEAN_ABORT_ON_PANIC=1`
for those upstream proofs stopped elaboration. The verifier permits the
stock behavior only in that one upstream module and checks the messages.
It runs `leanchecker -v Paper.TargetTests` on the resulting module with
aborts enabled. That replay passed.

For a separate diagnostic run, use the build command in the
[README](README.md) with `--out proof155 --explicit-entries --fresh`.
The verifier first checks the frozen source. In the temporary tree alone
it changes two `simp` invocations to use the four explicit matrix entry
lemmas instead of `cons_val` and checks the resulting source hash.
The two theorem statements stay fixed. All modules built in this mode
with aborts enabled and no panic messages. The 60 local `.olean` files
and `Check.olean` were byte-identical between the two builds. The test
module itself differs. These comparisons and the stock local replay are
independent of the optional full replay of imported libraries.
