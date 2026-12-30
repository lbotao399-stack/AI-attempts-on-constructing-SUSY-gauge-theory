# From smooth fields to a lower bound on the label quotient

The objects to compare are the concrete [free multiplet](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/FreeModel.lean)
and the quotient of [classical labels](../lattice_gap_statement_20261229/LatticeGap/Fields.lean)
by evaluations on smooth free fields. The latter use nonlinear curvature
and iterated covariant derivatives. Simply setting all commutators to
zero in that definition would change the question.

## 1. Passing to the leading jets

[`JtCore`](JtCore.lean) works on `polyDim n`, before the quotient
by classical identities. Keep the linear curvature and ordinary
derivatives in `linValue`. Denote the simultaneous kernel of these
readings by `symbolNull n`.

For a real parameter `s ≠ 0` multiply the potential and the fermion by
`s`, and multiply **each raw letter** by `1/s`. Scaling the fields
preserves the radial gauge and both free equations. Letter dilation
preserves the weight bound and commutes with the colour action.
[`JtJoint`](JtJoint.lean) and [`JtPath`](JtPath.lean) extract the
common factor before division. At zero their continuation evaluates
exactly the linear jets. [`JtWeak`](JtWeak.lean) checks continuity
against arbitrary algebraic linear readings of the Grassmann algebra
using finite sums of scalar curves times fixed values.

[`leading_rank`](JtRank.lean) applies the native rank lemma to those
readings. It compares dimensions of kernels. It does not require an
individual relation mixing several word lengths to survive the
scaling. Passing through the actual quotient of labels gives

~~~text
dim (polyDim n / symbolNull n) + dim (freeNull ∩ Label.dim n)
    ≤ dim (Label.dim n).
~~~

## 2. Reaching the invariant polynomials

[`WvSymbol`](WvSymbol.lean) gives the momentum, spinor and curvature
polynomials in the conventions of this lattice. At derivative order
`r`, [`mono_generated`](WvMonomial.lean) reaches bidegrees
`(r+2,r)` and `(r,r+2)` for the two curvature components, and
`(r+1,r)` and `(r,r+1)` for the spinors. It peels matched pairs from
a monomial using the four momentum components. [`WvProducts`](WvProducts.lean)
lifts products within the weight bound, with no empty word added.

The lift so far need not be invariant. [`HaOrient`](HaOrient.lean)
checks that the adjoint colour matrix has determinant one using a
triple trace. [`HaAction`](HaAction.lean) handles the order of colour
composition. [`HaAverage`](HaAverage.lean) averages in coordinates of
the finite-dimensional filtered space, using the inverse in the orbit
and the normalized gauge Haar measure. The averaged lift still maps to the
same invariant target. This proves that the range on `polyDim n` contains
`Low n`.

## 3. Separating the symbol by genuine solutions

[`super_separate`](PrbCentral.lean) separates the free superalgebra
by scalar substitutions on even generators and maps to finite exterior
algebras on odd generators. [`PrbOdd`](PrbOdd.lean) uses a finite
subspace and retraction on the odd support of each element.
[`PrbInterpolate`](PrbInterpolate.lean) handles the central variables
by polynomial interpolation with coefficients in a possibly
noncommutative algebra.

[`JetProbe`](JetProbe.lean) reduces a finite set of letter readings
to point evaluations of the spinor variables, with a colour and a
chirality. [`JetWave`](JetWave.lean) and [`JetMaxwell`](JetMaxwell.lean)
check the native Dirac equation and the curvature identities.
Write `k` for the resulting momentum, `H` for the antisymmetric
curvature and `u` for the spinor. Suppressing a constant colour, the
test fields at order `r` are

~~~text
A_ν(x) = (Σ_μ x_μ H_{μν}) (k·x)^r
ψ(x)   = (k·x)^r u.
~~~

[`JetCurl`](JetCurl.lean) computes the ordinary curl, including the
factor `r+2`. [`JetSolutions`](JetSolutions.lean) verifies radial gauge
and both equations. The [origin readings](JetRanges.lean) vanish off
the prescribed order and otherwise have nonzero multipliers `(r+2)r!`
and `r!`, respectively. Linear combinations realize all required
readings on the finite support of a given polynomial. No global
infinite-jet interpolation is used.

The potentials in that calculation can be complex. [`RlPost`](RlPost.lean)
commutes continuous real-linear maps with the derivatives, and
[`RlModel`](RlModel.lean) makes each real projection into a native
`Smooth.Free` field with the same fermion coefficients. On the line
`Re A + z Im A` every scalar reading is a polynomial in `z`
([`RlCurve`](RlCurve.lean), [`RlExtend`](RlExtend.lean)). Vanishing at
all real parameters implies vanishing at `z = i`. Consequently the
kernel on native linear readings is contained in the kernel of the
free symbol.

## 4. Returning to the physical list

[`all_jets`](RlSymbol.lean) combines the range and kernel arguments.
[`JtTransfer`](JtTransfer.lean) gives the dimension bound and an injection
modulo `freeNull`. The preceding [finite reading theorem](../overlap_sector_rank_20261231/RnkProbe.lean)
then supplies the probes. For the interacting inequality use
[`fixed_sizes`](../overlap_sector_rank_20261231/RnkSize.lean) at each
selection. This last step needs the frame, lattice facts, choice and
zero vacuum energy. The unconditional result proved here is the
lower bound. We do not assert unconditional equality of the two
free-space dimensions.

[`LfiComparison`](LfiComparison.lean) restores the prior sector data
using just the proved reading alternative. [`LfiBridge`](LfiBridge.lean)
transports the programme and interval conclusions. The six roots in
[`MfiEnd`](MfiEnd.lean) and the two unconditional separation results
in [`RlSymbol`](RlSymbol.lean) have exact types checked by the kernel
client.

## Checks and attribution

We compiled the 43 additions twice against two previously checked
4,376-module trees. No parent module imports an addition. All 4,419
source and object pairs matched between the resulting trees. The
3,196 statement and support modules came from the second tree.
With Lean 4.19.0 (`6caaee842e94`) and `--trust=0` for compilation,
the empty-environment replay accepted 103,029 project constants and
4,443 declaration checks. The only axioms were `propext`,
`Classical.choice` and `Quot.sound`. The generated kernel client's
SHA256 was `faefe1f57214bf434bcc92dcd85267574f25f24fc431bd95d1a218cd735e36e0`.

We also traversed the types and bodies in the imported environment.
The three unconditional results use the jet, interpolation, real
projection, Haar and tangent-rank proofs. They do
not use `Programme`, `FieldEquations` or the short-distance frame.
Both interval proofs use those free results and the sector proof.
The three reduced statements contain neither `FieldEquations` nor the
free test as a premise. Their proofs do not use the original mixture
limit or a theorem deducing it. A direct check of the flattened fields
can be made in the staged project environment with

~~~lean
import MfiEnd
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fields := fun n => (getStructureFieldsFlattened env n (includeSubobjectFields := false)).toList
  unless (fields ``LatticeDag.Energy.FamilyEstimates).length == 8 do throwError "family"
  for (old, new, k) in [(``LatticeOpen.CommonLeaves, ``LinearJets.JetInputs, 24),
      (``LatticeOpen.OpenLeaves, ``LinearJets.JetRegulated, 26),
      (``LatticeOpen.MasslessLeaves, ``LinearJets.JetZeroMass, 25)] do
    let lhs := fields old
    let rhs := fields new
    unless lhs.length == k && ((lhs.erase `freeLimitLevel).erase `fieldEquations) == rhs &&
        rhs.length + 2 == lhs.length do throwError "fields differ"
~~~

The lattice definitions, free model, DAG and native leaves come from
Hope7Happiness and Claude Opus 5.6 on [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
The SU(2) implementation and normalized gauge measure use the upstream
XuGap modules. [#2105](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2105)
and [#2108](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2108)
supply the parent and its verification record. Li Botao and OpenAI
Codex GPT-6 also prove the mixture rank reduction in #2093. The new
contribution here is the all-weight construction of the free readings,
the resulting field-equation inequality, and its use on both lists.
