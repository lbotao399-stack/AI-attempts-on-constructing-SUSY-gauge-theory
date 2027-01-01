# The leaves

This file lists 78 leaves. **27 of them are proved in Lean on `main`** (merged with [#1978](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1978) and [#1980](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1980)); the other 51 were open at those merges. The [current list for `Final`](../lattice_gap_open_20261230/README.md) has 24 open leaves at gluino mass 0 and 25 with a small mass.

| proved leaves | package |
|---|---|
| `WordSpace`, `TubeFunction`, `TubeContinuation`, `RealTimeFields`, `CovariantCyclic`, `Swap`, `PoincareAction`, `CentralMeasure`, `SectorFibres`, `LorentzFixed` | `reconstruction_leaves_20261230` |
| `GridTranslation D.raw`, `SeamTranslation D.raw`, `ReflectedIntegral` | `lattice_moves_20261230` |
| `ProductsDense`, `JointSmearing`, `ConstantPair` | `schwartz_kernel_20261230` |
| `FieldAtPoint`, `ProductsConverge` | `point_forms_20261230` |
| `Localization` | `sector_root_20261230` |
| `LimitFormBounded` | `limit_form_bounded_20261230` |
| `SectorVacuum` | `sector_vacuum_20261230` |
| `SectorCharges` | `sector_charges_20261230` |
| `FluxAtRealTime` | `flux_real_time_20261230` |
| `TorusSum` | `torus_ward_sum_20261230` |
| `LocalWard`, `ShellLimit` | `shell_transfer_20261230` |
| `Chessboard` | `chessboard_20261230` |

They are still written as hypotheses of `final_of_leaves`. With them the nodes `SectorExpansion`, `AuxiliaryTransfer` and `Disintegration` of #1713 have no open leaf left.
Rows below that name a branch or a pull request for one of these 27 were written before the merge.

Anyone may take a free one of the open ones. Please write one line with its name on [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) before you start.

`CONSISTENCY.md` compares the text of every leaf with the sentence of the notes that it stands for. `CORE.md` lists the leaves that need physics input and leaves out the rest. `STATEMENTS.md` gives the exact Lean proposition and the premises of each leaf.
76 of the leaves are hypotheses of `final_of_leaves` or `final_of_core`. Of the other two, `ReflectedIntegral` helps to choose the maps of `Renorm` (`null_refl`), and `FreeLimitLevel` is used on paper in the proof of `SectorFreeLimit`.

## Leaves without a paper proof

- **`JointSmearing`, `ProductsDense`** are standard facts about Schwartz functions and are not in the notes; upstream proved both in Lean ([#1833](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1833)).
- `ReflectionPositiveO` (the step from the plane of the note to ours) has only the short argument of [#1913](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1913) (merged, accepted conditionally in #1920).
- The notes order the letters of each field, `Final` does not. Six leaves are about ordered fields, their names end in `O`; the leaf `Contact` below joins the two.
- Most other paper proofs about the lattice are **conditional** on the renormalization group estimates of the November manuscript, which are not proved unconditionally.

## Possible weaker texts

- `ReflectionPositiveO`: choose "for late i" after a finite set of labels, instead of one i for all labels. The bound on the words would then come from `ManyFieldsO`. Not checked: the uniform boundedness argument is on paper only; a scalar continuous at each cutoff is needed and is not in `Conventions`; that `cell_limit` needs only this form was read, not compiled; the other uses (`Refl4.lean`, `Two.lean`) were not looked at. No text changes for now.

- `EuclideanWardO`, `ConservedBeside` and `VariationDescends`: done in `final_of_small`. They follow from two leaves about the currents `J`, `WardBesideHalf` and `OuterDecayHalf` (`LatticeDag/Split/WardHalf.lean`); the halves for `J̄` are proved from them by the reflection of the time axis. `ConnectedOnce` of an earlier proposal is `WardBeside`, now a theorem; the number `c` is now a clause of its own.

## What `Final` does not say

`Final` says less than Gap application (7) in `mass_gap_20261227`, in two ways: it speaks about one trajectory, the note about almost every coupling; and the gap may depend on the vacuum.

## Leaves that need no lattice estimate and have a paper proof

Closed statements about one theory, or about Euclidean functions with stated properties. No link field and no renormalization group occurs.
The six about Euclidean functions (`WordSpace`, `TubeFunction`, `TubeContinuation`, `RealTimeFields`, `CovariantCyclic`, `Swap`) are proved.

| leaf | paper proof | size | who |
|---|---|---|---|
| `PoincareAction` | OA Schedule rotations Thm 3; Schedule symmetry Thm 4 (b) | large | proved on `main` |
| `SectorFibres`, `CentralMeasure` | OA Sectors Thm 3 (a) | large, Mathlib has no direct integral of Hilbert spaces | both proved on `main` |
| `SectorVacuum` | OA Sectors Thm 3 (c) | | proved in Lean, [#1941](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1941) |
| `SectorCharges` | OA Sectors Thm 3 (b) | | proved in Lean by upstream, #1951 |

For `CentralMeasure` and `SectorFibres`, `dot_d12_supported_sector_20261230` (Lean 4.32) has the closest theorems: the normalization of the vacuum vectors in the fibres and the ground space of the fibre. It proves none of the leaves.
**Claimed by us, text frozen:** `AverageClosed` (Ring §6): closed, about every theory with nine stated properties; `AnalyticMoment` (Vacuum energy, Lemma 6 (a)): closed, about one holomorphic function.

**Not in the list:**
- `LorentzFixed` (U10; proved on `main` with unchanged text, by an argument in real time): the paper proof of the notes starts from Euclidean words, the leaf from real time. The first step is the continuation to Euclidean points (theorem of Bargmann, Hall and Wightman); the paper has one paragraph on it.
- `FluxAtRealTime` and `WardAtRealTime`: closed; one argument for both, OA `overlap_locality_dec26.md` Theorem 2. The first is proved in Lean by upstream ([#1933](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1933), without the premise `e = 0`). `WardAtRealTime` is proved in Lean by upstream too, with this text (branch `claude/ward-real-time-20261230`, PR to follow).
- `Chessboard` (proved on `main` by upstream, text unchanged): needs no new estimate, because all of them are among its premises, but it is about the torus and the lattice. The note uses cells of side 1/2, the leaf cells of side `2 m a₀`.

## For which data does a leaf hold?

`final_of_leaves` takes data (`P`, `D`, `X`, `E`, `n`) and all leaves about **these** data. A leaf is not claimed for all data. An AI review asked for each leaf
whether it holds for every choice of the data that satisfies the stated conditions.

- **Closed statements.** `ConstantPair`, `LocalWard`, `TorusSum`, `ShellLimit`, `FluxAtRealTime`, `WardAtRealTime`, `AverageClosed`, `AnalyticMoment`, `FamilyAnalysis`, the leaves about sectors and the leaves about one limit theory do not mention the lattice data.
- **Every admissible data:** `GridTranslation D.raw`, `SeamTranslation D.raw`, `ReflectedIntegral`, `FluxNonneg` (finite lattices, exact; the first two use only `Grid D`).
- **The renormalized fields have the right size.** `Renormalization` allows a factor `1 + |log a|`, which would break `FilledCellsO`, `PeriodicBound`, `PeriodicLimits`, `TwistedPair` and what follows from them.
  This is the content of these leaves: prove them for the fields of the notes, not for a general `P.R`, `D.R`, `X.R0`, `X.Z`.
  The same holds for the subtraction of lower fields and for completeness: `P.R` could send all fields above dimension 3 to 0, or treat the axes differently.
  Then `Derivatives`, `FieldEquations`, `SectorFreeLimit` or `Rotations` is false.
- **Thinner selections.** The leaves speak of any `Selection P.R`. The notes pass to a further subsequence, on which the matrices and all fields of bounded dimension converge.
  This does not change the limits of the selection, so a proof may do the same.
- **The averaged scalar of the notes** satisfies the conditions on `D.z` only if the average is taken on the periodic lattice. A test function that is moved over the edge of the box must come back on the other side.
- **The lattices.** `Grid` is about the periods and about `D.a₀`. `MassComparisonO` ties `D.R` to `P.R` at positive mass; at mass 0 the choice `Renorm` already gives them the same coefficients. For unrelated data both leaves are false.
- **The Euclidean functions and label operations.** `E` is chosen by whoever proves the leaves; `PointFunctions`, `Rotations`, `Derivatives`, `FieldEquations` say that it is the limit of the lattice functions with the operations of the notes.
  For renormalized fields that are all 0, every leaf about the fields of A holds except `SectorFreeLimit`: it carries the statement that the limit is not trivial.
- **The names.** `n` and the constants of `P.limit` are chosen by whoever proves the leaves. The leaves of `Charges.lean`, `ConservedBeside`, `FluxFormula` and `EuclideanWardO` say that the choice
  is the multiplet of the notes; `EuclideanWardO` fixes the relative factor of currents and charges. Most of them are false for other names. The leaves of `Ring.lean` need no further condition once these hold.
- **The partition functions.** The eight core leaves of `Energy/Family.lean` are about one `Disk`: the scalar and the continuations of the notes. With another scalar `EnergyGrowth` asks for more than the notes prove (`Checks/FamilyModel.lean`).
- **The small torus.** `TwistedPair` needs the side `X.d` in the window of MG Twisted pair (1), and profiles fixed before the coupling.
- **The coupling.** `LogLower` and `TwistedPair` need one renormalized coupling for all periods. The **bare** coupling and the constants `X.Z` of the notes do depend on the period
  (OA Antiperiodic common §1: "one bare coupling for each pair `(d,N)`"), so equality of the bare numbers is not the condition.

## Attacks

"Attacked" means: a reviewer who did not write the leaf (Gemini 4 Carbon High, an AI) tried to refute it, alone and together with the other leaves of
its group. "Survived" does not mean proved. The last column says why the leaf is not contradictory. A small Lean model tests
signs and quantifiers; it does not show that the lattice theory satisfies the leaf.

"Trivial witness?" is about leaves of the form "there are data such that ...". `YES` means: a trivial choice of the data makes the leaf
equivalent to what it is used for, so it is no smaller step. `no`: the data are constrained. `none`: no data are claimed to exist, or only numbers.

| leaf | file | attacked | verdict | satisfiable because | trivial witness? |
|---|---|---|---|---|---|
| `Grid` | `Bounds` | yes | **proved** for the lattices of the notes (`Split/Lattice.lean`, `ExplicitLattice.grid`); model `dyadic` (Lean, `model_grid`); on the notes' trajectory `m = 8 M₀ 3^k`, periods `3^p` | none: Only integers (q, m, H): spacings and sides are commensurable. |
| `GridTranslation` | `Bounds` | yes | the attack missed an error that upstream found: false for a scalar `D.z` that is not translation invariant. The leaf is now `GridTranslation D.raw`, without the scalar | Lean model (`model_translation`); supports stay away from the seam, so no sign and no wrapping occurs | none: No existential. |
| `FilledCellsO` | `Ordered/Bridge` | yes | survived | holds for the model of the other bounds leaves; from Limits §3 (6) and Common (3) on paper; `|w|` and the distances are bounded at a fixed period, so one threshold in the cutoff serves all words; not needed for `Final` since #2463 (`FixedWords.final_of_massless_seven`); the definition and the older roots stay | not checked |
| `ReflectionPositiveO` | `Ordered/Bridge` | yes | survived; one odd and two odd fields tested numerically on the exact 4D integral, all four axes | Lean model (`model_reflection`); the shift by half a spacing vanishes in the cutoff limit | not checked |
| `MassComparisonO` | `Ordered/Bridge` | yes | survived | `m = 0` in Lean (`model_mass`); for `m > 0` one more derivative makes the test functions precompact | not checked |
| `ManyFieldsO` | `Ordered/Large` | yes | repaired 2026-12-30 (stated for the fields of the notes at mass 0; for `P.R` it was of no use, see `Chessboard`); attacked again, survived | the statement of Operators Prop. 1; free massless fields: separated supports in the box limit the number of factors | not checked |
| `SeparatedWordsO` | `Ordered/Large` | yes | survived | free fields; separated words are obtained from ordered ones by rotations and exchange | not checked |
| `EuclideanWardO` | `Ordered/Large` | yes | survived; the review had also the clause that total variations vanish, which is now proved (`total_of_chargeAction`); needs zero vacuum energy | on paper: three free vector multiplets, where the current is nonzero and its flux around a field is one unit; a cutoff function exists for every separated word (Lean) | not checked |
| `Contact` | `Ordered/Root` | yes | **refuted, then repaired 2026-12-30**: for labels outside `D.G` the scalar `D.z` is free, so no bound can hold there. It now speaks about labels in `D.G` only, which is all that `plain_of_ordered` needs; the scalar condition holds in the whole box. Second attack: the leaf fails for other scalars `D.z` that satisfy `Renorm`, so `D` and `o` must be the two sets of fields of the notes, chosen together; for them the order of the quantifiers is that of #1910 Theorem 2 A | with equal scalars both sides agree up to dimension 6, where a field has no contact inside | not checked |
| `SeamTranslation` | `Seam` | yes | true: proved in Lean from `Grid D` alone, by upstream (#1832) and again by the reviewer; it is the only step that was missing for `Chessboard` | Lean model with nonzero fields (`Checks/SeamModel.lean`) | none: No existential. |
| `ReflectedIntegral` | `SameLimit` | yes | survived; numerical test of the full integrand for `n = 2, 3, 4`, all axes, words of 2 and 4 gluinos across the seam | true for every trajectory: change of variables in the links and in the gluino with determinant 1 | none: No existential. |
| `PointFunctions` | `FieldNodes` | yes | survived; the note assumes zero vacuum energy, now a premise (`Energy.Choice`) | nonzero two-dimensional model of `Axioms` and the reconstruction (Lean, `model_axioms`, `modelSpace`) | none: The point functions G are data of Euclid, fixed almost everywhere by the limit s.S. |
| `Translations` | `FieldNodes` | yes | survived | the functions depend on differences only; nonzero two-dimensional model of `Axioms` and the reconstruction (Lean, `model_axioms`, `modelSpace`) | none: No existential. |
| `Rotations` | `FieldNodes` | yes | survived; same premise as `PointFunctions` | `spinor_rot_poly`, `spinor_star_rot` (Lean): rotations and adjoint of spinors fit together; free theory | none: The rotations o.rot are data of Euclid, tied to s.S. |
| `Derivatives` | `FieldNodes` | yes | survived; condition on `P.R`: no note chooses it for all dimensions at once | free theory; fields normalized at a small scale (Field equations, Corollary 1) | none: The derivatives o.der are data of Euclid, tied to s.S. |
| `ReflectionPositivity` | `FieldNodes` | yes | survived; signs of odd fields checked | `form_hermitian` (Lean); nonzero two-dimensional model of `Axioms` and the reconstruction (Lean, `model_axioms`, `modelSpace`) | none: Only C; the adjoint o.star is tied to s.S. |
| `FieldEquations` | `FieldNodes` | yes | survived; excludes nothing alone, with `NullFields` the dimensions are equal | ranks 0, 0, 16, 40 in dimensions 3, 7/2, 4, 9/2 agree with the free count | none: An inequality of dimensions. |
| `WordSpace` | `FieldNodes` | yes | survived | `form_hermitian` (Lean) and the space of the model | no: The Hilbert space must carry vectors of words with the inner products s.S; unique up to a unitary map. |
| `PoincareAction` | `FieldNodes` | yes | survived | standard: `bounded` gives a contraction semigroup, rotations give the cone; model | no: The representation must move the word vectors in the given way; these span the space. |
| `RealTimeFields` | `FieldNodes` | yes | survived; the added clause `field_bound` is sufficient | `OperatorBound` is uniform in the length of words; model | no: Vacuum and fields are tied to the Euclidean vectors by Quantized. |
| `CovariantCyclic` | `FieldNodes` | yes | survived, again in the weaker form (density in the norm only) | words at positive times are a core; model with two vacua | none: w is an approximation in the span of local vectors, as usual. |
| `TubeContinuation` | `FieldNodes` | yes | survived | only strictly ordered times are asked, these points are inside the tube; model | no: The function W is unique: it is fixed at Euclidean points and must have the operators as boundary values. |
| `Swap` | `FieldNodes` | yes | survived | edge of the wedge with covariance; model | none: No existential. |
| `SectorFreeLimit` | `FieldNodes` | yes | survived, again with `CanonicalSize` | one null set, since each `Label.dim n` is finite-dimensional; averages over boxes; two steps are ours, not in a note | no more: As `FreeLimit`. |
| `FreeLimitLevel` (no hypothesis any more) | `FreeLevel` | yes | as `FreeLimit`, to which it is equivalent (`freeLimit_iff`): survived, again with `CanonicalSize`: logarithms and mixing with lower fields by powers of a mass are allowed (Lean, `canonicalSize_of_graded_log`) | free massless theory on a graded complement; `Label.dim n = ⊥` for `n < 6` (Lean) | no more: `CanonicalSize` fixes the scale of `T q` up to a small power. Without it the leaf followed from its conclusion. `Γ` is still not the free form. |
| `Chessboard` | `Chessboard` | yes | the third attack found a gap for positive mass: `ManyFields` was about `P.R`, reflection positivity is about `D.R`, and `MassComparison` compares only words of a fixed length (abstract counterexample in Lean). `ManyFields` is now about `D`; attacked again: not refuted, but the proof needs cyclic translations, which no premise gave (abstract counterexample in Lean). They are now the leaf `SeamTranslation`; the review of that leaf found nothing else missing, and proved the abstract chessboard inequality in one direction, for any even number of cells | holds with `OperatorBound` of the free theory | none: Numbers N, C, s. All facts that its proof uses are premises. |
| `ChargeScale` | `Charges` | yes | survived | Lean model with 11 nonzero fields (`modelT`) | none: No free data; numbers of the theory are nonzero. |
| `LabelAlgebra` | `Charges` | yes | survived | `modelT` (Lean) | none: Identities for the given variations. |
| `ChargeSpin` | `Charges` | yes | survived | `modelT` (Lean) | none: Identities for the given variations and rotations. |
| `ChargeAction` | `Charges` | yes | survived | free supersymmetric theory; the minus sign agrees with positive energy | none: Identities for the given charges and fields. |
| `ChiralLabels` | `Charges` | yes | survived | `modelT` (Lean) | none: Identities for given labels. |
| `CurrentVariations` | `Charges` | yes | survived | `modelT` (Lean), and exact arithmetic at one momentum: 24 dimensions, no field forced to 0 | none: Identities for given labels and numbers of the theory. |
| `Reflection` | `Charges` | yes | survived | `modelT` (Lean), with constant -1 for the currents | none: Only numbers; the clauses repeat clauses of the multiplet, so little is gained, but no witness is free. |
| `PowerDecay` | `Charges` | yes | survived; it is an argument by contradiction: its premises are false in the theory we want | its premise excludes every theory with an anomaly; needs asymptotic freedom, a free massless theory violates it | none: Numbers c, C. Doubt: vacuous when the anomaly is nonzero, so given LogLower it is equivalent to AnomalyNonzero. |
| `LogLower` | `Charges` | yes | survived; needs one renormalized coupling for all periods, see above | scaling checked: `r⁸ · r⁻⁶ / log²`; positive test functions | no: Tests f, g may be chosen, but the limit b must be nonzero for the actual two-point function. |
| `WardAtRealTime` | `Witness/Root` | yes | survived; signs, factors `i`, parity and locality recomputed | free multiplet; any generalized free field with a tensor current | not checked |
| `SpinTable` | `Ring` | yes | survived | count of labels 6, 24, 85 by spin; one type (0,1) is left after the field equations | no: Labels must have given spin and dimension and span the actual space. |
| `SquareNotClosed` | `Ring` | yes | survived | the only highest left scalar of dimension 4 is the square of the plus field; false without the anomaly, which is assumed. Not a consequence of the other premises: `SU(2)` times a free `U(1)` violates it (on paper), and a theory with the premises can be extended by labels that violate it. So it is a statement about the fields of this lattice theory | none: No existential over data. |
| `InfinitesimalExact` | `Ring` | yes | survived | boundary cases of dimension 3 and 3.5 checked by weights | no: W must be a primitive of the infinitesimal rotation. Doubt: elementary to pass to RotationTrivial, so little smaller. |
| `EuclideanExpansion` | `Ring` | yes | survived | free composite fields; separated words reduce to time order by rotations and exchange | no: One coefficient D for all words, with an error of a power of the distance, for functions fixed by the theory. |
| `NeutralExact` | `Ring` | yes | survived; same content as `Xi.ChargeFour` | the charge acts by powers of `i`; weights of `Q̄_-` agree | no: The charge ch must act on φ and the variations with prescribed signs. |
| `AverageClosed` | `Ring` | yes | survived | average over rotations; uses `Q̄ φ = 0` | none: Numbers δ, r, C. |
| `JointSmearing` | `SectorNodes` | yes | survived; stronger than the usual kernel theorem because the values are vectors | `two_jointSmearing` (Lean, all `k`); Schwartz space is nuclear, or expand in Hermite functions | no: Φ must agree with products of fields on product tests; unique by density. |
| `ProductsDense` | `SectorNodes` | yes | survived | `k = 0` proved in Lean; `k ≥ 1` by Hermite functions and a cutoff | none: No existential over data. |
| `TubeFunction` | `SectorNodes` | yes | survived | `k = 0` proved in Lean; the time gaps of `f` give one kernel for all theories | no: One function for all theories; its boundary values fix it. |
| `Localization` | `SectorNodes` | yes | survived | `two_localization` (Lean) | no: The operator must commute with the energy and the fields and give the stated scalar products. |
| `ProductsConverge` | `SectorNodes` | yes | survived | `two_productsConverge` (Lean); different points of one time are spacelike | no: The limit is unique, and convergence is required. |
| `FieldAtPoint` | `SectorNodes` | yes | survived | `two_fieldAtPoint` (Lean) | no: The form is a limit of smeared fields, hence unique. |
| `LimitFormBounded` | `SectorNodes` | yes | survived | proved in Lean for energy 0 and every Hilbert space | none: Numbers C and M. |
| `LorentzFixed` | `SectorNodes` | yes | survived; false without locality: explicit counterexample over `SL(2,C)/SL(2,Z)` | rotating a Euclidean word by 2π gives `e^{-2πK} = ±1` on the fixed vectors, so each boost generator `K` is 0 there; two-sector model (Lean) | none: No existential. |
| `CentralMeasure` | `SectorNodes` | yes | survived | `twoC` (Lean); the Hilbert space is separable because words over countably many tests are dense | no: A measure at one point fails unless the vacuum is unique: the clause total needs all invariant vectors. |
| `SectorFibres` | `SectorNodes` | yes | survived, again with the weaker conclusion `FibreLaws` | `two_fibres` (Lean); one null set is enough because a countable dense set of tests decides all | no: The fibre spaces must reproduce the expectation values of almost every sector. |
| `SectorCharges` | `SectorNodes` | yes | survived, again with the weaker conclusion `ChargeLaws`; the removed part is really proved without a new hypothesis | two-sector model (Lean); the charges commute with the sectors on local vectors | no: The charges must have the given commutators with all fields of the fibre. |
| `SectorVacuum` | `SectorNodes` | yes | survived, again with `FibreLaws` and the cone as premises; two copies of a vacuum in one fibre are excluded by cyclicity or by `Central.total` | two-sector model (Lean) | none: No existential. |
| `ConstantPair` | `XiTransfer` | yes | survived; the reviewer gives a full paper proof | true theorem of analysis; nonzero model `c (∫f)(∫g)` (Lean) | none: One number c. |
| `LocalWard` | `XiTransfer` | yes | survived; the exponent `9/10` checked for all dimensions | `Pair` forces nonzero fields and zero energy (Lean); true consequence on paper | none: No existential over data. |
| `TorusSum` | `XiTransfer` | yes | survived; signs, overlaps across the seam and one-field words checked; paper proof given | true for every theory; `par² = 1` (Lean) | none: No existential over data. |
| `ShellLimit` | `XiTransfer` | yes | survived; the missing evenness of `D j` follows from the first conclusion at `A = B = -1` (Lean) | `χ₁ = 0, D = 0`; on paper the expansion (6,6,12) | none: No existential over data. |
| `TwistedPair` | `Xi` | yes | survived, again in the weaker form without the upper bound (zero modes, signs and a vanishing vacuum checked); needs the side, the profiles and the scalar of the notes, see above | four zero modes give a nonzero positive pair; signs of the plus bilinear square to +1 | no more: The free scalar was removed. The leaf is: vacuum positive, pair at least `c` times the vacuum. |
| `PeriodicBound` | `Xi` | yes | survived twice; the cutoff may depend on the tests, which is weaker than the note and enough for our proof | nonempty premise (Lean); note Main gap §3 | none: Numbers C and seminorms. The lower bound of the vacuum relative to the numerators is part of the leaf. |
| `PeriodicLimits` | `Xi` | yes | survived twice; it does not follow from `PeriodicBound`: that says nothing about the words of A, and its cutoff depends on the tests | countable dense set of tests and a diagonal sequence | no: Only subsequences may be chosen, and along them all correlation functions must converge. |
| `PeriodicLocal` | `Xi` | yes | survived twice, **then repaired 2026-12-30**: the clause `der` did not tie `E` and `X.R0` to `P` (counterexample with `E = 0`, in Lean). It has now the premises `SeparatedWords`, `Derivatives`, `MassZero`, `NullInP` | the shift is periodic on all four axes; the twist acts trivially on gauge invariant fields | none: No existential. |
| `NullInP` | `Xi` | yes | survived twice; true only because the mean value of A is subtracted | a field that is 0 in A is a multiple of the field equations | none: No existential. |
| `SameExpansion` | `Xi` | yes | survived | a mean value that differs between A and P is absorbed by the nonzero one-point values | no: The same coefficients must serve the two functionals ω and ν. It is a clause of the parent, taken verbatim. |
| `PartitionHolomorphic` | `Split/Partition` | yes | routine, closed; not proved here | the coupling occurs only in the exponent of the Wilson weight, link space is compact | none |
| `PartitionBound` | `Split/Partition` | yes | the bound of `PartitionSize`, same place in the notes; not needed for `Final` since #2558, which asks for `PartitionSize` itself; the definition and the older roots stay. The part for the twisted boundary condition is claimed by upstream on #1686, paper | as `PartitionSize` | not checked |
| `PartitionSize` | `Energy/Family` | yes | survived; in `final_of_lattices` it follows from the two rows above. The list for `Final` asks for it as a leaf since #2558 (`RealSlopes.final_of_massless_five`), holomorphy included | compact link variables and a finite Grassmann integral; the constant counts volume in physical units | not checked |
| `OnePoint` | `Energy/Family` | yes | survived | one coupling for each lattice; nothing uniform in the coupling is claimed | not checked |
| `TwistBound` | `Energy/Family` | yes | survived | a limit statement at a fixed period; `Z_P = Z_A` satisfies it; not needed for `Final` since #2620, since #2651 with `PressureRatio.Comparison` instead; the definition and the older roots stay | not checked |
| `SmallBoxes` | `Energy/Family` | yes | survived | finitely many boxes, constant may depend on `k`; not needed for `Final` since #2545 (`FirstPeriod.final_of_massless_six`, with `PointFloor` instead); the definition and the older roots stay | not checked |
| `CouplingRate` | `Energy/Family` | yes | survived | in the notes the bare coupling solves a fitting condition in each box; the solution is a uniform limit of a contraction, so it is holomorphic (trajectory note, §2); not needed for `Final` since #2558 (`RealSlopes.final_of_massless_five`); the definition and the older roots stay | not checked |
| `TwoBoxes` | `Energy/Family` | yes | survived | for the lattices of the notes `side` and `size` are proved, and `coupling` is the leaf `CouplingShift`; the two lattices are the same lattice; `K`, `C₁` come from the choice of the family; since #2591 the list for `Final` has `TrialShift.Narrow` in place of `CouplingShift`; the definitions and the older roots stay | not checked |
| `EnergyGrowth` | `Energy/Family` | yes | survived | `e = 0`; numerical model in `Checks/FamilyModel.lean` | not checked |
| `EnergyNonneg` | `Energy/Family` | yes | survived | `e = 0`; numerical model in `Checks/FamilyModel.lean`; not needed for `Final` since #2620, since #2651 with `PressureRatio.AtScaleSign` instead; the definition and the older roots stay | not checked |
| `FluxNonneg` | `Energy/Family` | yes | survived | the Pfaffian is nonnegative at mass 0 | not checked |
| `AnalyticMoment` | `Energy/Family` | yes | survived | constant function 1; the attack gives a complete proof on paper (see the energy table) | not checked |
| `FamilyAnalysis` | `Energy/Family` | yes | survived | model `e = 1/(i+1)`; the attack checked the seven steps on paper | not checked |
| `FluxFormula` | `Energy/Flux` | yes | **refuted, then repaired 2026-12-30** (Lean proof of the failure by the reviewer): if `h = 1` on the whole box, its derivative vanishes there and the flux is 0. Now `h` and `g` are fixed before the period, as in `BoxFlux`. A version with the support of `h` inside the box survived the second attack; the present text is weaker | Vacuum energy (9)-(14) with `κ_i = ± a_i`; `overlap_flux_fixed_period_dec30.md` (2) with `κ_i = -a_i` | not checked |
| `ConservedBeside` | `Energy/Odd` | yes | survived; for the empty word it is exact | free massless fermion: Weyl equation | not checked |
| `FluxAtRealTime` | `Energy` | yes | survived; sign and factor checked for the free Weyl fermion | the review gives a paper argument that needs no Lorentz covariance of the currents: the jump of the smeared function has derivative 0, so it is constant; now proved in Lean by upstream (#1933) | none: No existential. |

## Wanted for `FixedPeriodBound` and `LimitBound`

All names are in `LatticeDag.BoundsSplit` (`LatticeDag/Bounds.lean`). OA = `n1/research/overlap_adjoint_20261205`. "Conditional" = the note assumes the
estimates of the November manuscript (PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`). `W0` = `wordVal D.R D.z`: expectation of an ordered product of
smeared fields minus the scalar of the notes, gluino mass 0. No leaf has a Lean proof upstream.

| Lean name | wanted, in one sentence | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `Grid` (B1) | On the chosen trajectory the first spacing `a₀` is a multiple of every `a N`, and the periods are `2H` cells of side `2 m a₀` with `m` as large as we want. | OA `overlap_schedule_common_dec26.md` (1), (4), blob `c07cdcd69795530093b3566ba10ce8640ca61923`; OA `overlap_schedule_limits_dec26.md` §3, blob `6cb1cb6755310124994ad9b99596bf95b2c66336`; same trajectory for the other nodes: OA `overlap_gap_application_dec27.md` §1, blob `73c0755ff6ccb44c5aed0196ce2dcff814558b8f` | none | one trajectory of our type with the selected periods; elementary | nobody |
| `GridTranslation D.raw` (B3) | The expectation of a word of fields **without subtraction** does not change under a translation by a vector of `a₀ ℤ⁴`, exactly, if no support crosses the seam. The scalar is a separate condition, `ScalarTranslation D` in the choice `Renorm`; `gridTranslation_of_raw` joins them (`Shift.lean`). | OA `overlap_schedule_translations_dec26.md` (3), blob `5f988c639db34254db83b538ce41e709b3d2a66e` | none found | invariance of the Haar measure, the action and the Berezin integral of U01 under a lattice shift, with the spin sign at the seam; true for every `D` with `Grid D` | **upstream**: proved in Lean in [#1832](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1832), not merged; its `verify.py --objects` passed here |
| `SeamTranslation D.raw` (B3') | As B3, but each field may also go back into the box by its own number of periods, with one sign for each odd field and each passage through the seam. `Chessboard` needs it for the reflections in all cell walls. It contains B3 (`gridTranslation_of_seam`); `seamTranslation_of_raw` adds the scalar (`Seam.lean`). | OA `overlap_schedule_translations_dec26.md` (3) for the shift; the notes use the cyclic form without a proof (Operators, Lemma 1 (17)) | none found | the same change of variables as for B3, with the sign of the gluino; true for every `D` with `Grid D` | **upstream**: proved in Lean in [#1832](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1832), not merged; its `verify.py --objects` passed here |
| `ReflectionPositiveO` (B4) | For words in the positive half of any axis the matrix of `W0 (Θ F_i · F_j)` is positive up to an error that vanishes with the cutoff. | OA `overlap_schedule_reflection_dec26.md` §1 Claim (1), §5 (13), (14), blob `beb174559c379ad9e4ffc9b8e89671e49aeee1ba`; conditional | none for the overlap action | the step from the plane `(k+1/2) a₀` of the note to the coordinate plane 0: the limit at a fixed period is invariant under real translations (#1913 §2, merged, accepted conditionally in #1920) | nobody |
| `FilledCellsO` (B6) | (Not needed for `Final` since #2463 (`FixedWords.final_of_massless_seven`); the definition and the older roots stay.) The expectation of a word with at most `k` fields in each cell of the torus is at most `K^(number of cells)`, `K` independent of period and cutoff. Two steps with one scalar `u`: `VacuumLower u` (`\|Z\| ≥ exp(u - C side⁴)`) and `FilledNumerator D u` (the undivided integral is at most `e^u K^(number of cells)`); `filledCells` puts them together. **Not split further:** #1766 (merged, `ef87d570d`) proves in Lean the steps after the renormalization group estimates (recursion, sums, extraction) and ends in this statement (`XuGap.Filled.cell_bound`). Its hypothesis "there is a representation" is equivalent to `FilledNumerator`, by a trivial choice of the expansion, so it is not a smaller leaf. **Missing:** (i) the actual expansion, with entries, sheets and terms fixed by definitions (on paper: `post100_actual_physical_source33_20261230/B7`); (ii) its identity with the numerator; (iii) **the field dictionary**, a separate obligation about the chosen `D.R`: the single field of the notes is `D.R.smear` minus the scalar `D.z`; (iv) the estimates `Sources` and `Account` of #1766. Cell walls: the unshifted cells of that note are ours. | OA `overlap_schedule_operators_dec26.md` Prop. 1 (11), blob `5fdc4007b02847b5bae766d53876d553a19fee4e` (shortest: density at level 0, no observation); or OA `overlap_schedule_limits_dec26.md` §3 (2)-(7), §2 (1); conditional; first step: OA `overlap_schedule_common_dec26.md` §1 (3), conditional | Lean `XuGap.Filled.cell_bound` (#1766), conditional on `CellSources` and `VacuumLower`; scalar recursion: Lean `OriginalMixedScaleVolume944`, `OriginalMixedScaleBootstrap944`; #1721 `B1` (empty word only, paper); #1724 rough packing; #1726 rare flags; #1731 `NP/U1-actual-canonical-fixed-resolution-…` (paper: period-uniform bound at one fixed resolution, canonical fields only) | the estimates of U03 and U04 for the actual integral. From them the notes prove the bound with fields in every cell, constant uniform in the period, already divided by `Z` (audit in #1757, on paper). For the first step #1721 `B1` takes the Common lower bound as an input, so it is no independent proof | upstream (Dot), claimed on #1686, 2026-12-29 23:49 UTC; needs `VacuumLower` with the same `u` |
| `MassComparisonO` (B7) | At a fixed period the words with mass `m = a ρ` and their own subtractions have the same cutoff limit as the massless words, uniformly on bounded test functions. The scalar of `P.R` is `tiedScalar`: each single field has the mean value that it has in the notes (`scalar_unique`: there is no other choice, up to an error that tends to 0). | #1628 `mass_gap_d01_common_residual_trajectory_20261229/products.md` §4 (4), blob `66517c580bb313e7e39b2dd7e772f139223d7f7b`; `limits.md` §1, blob `5d190d946f525ee1dacea313d1352155faa1e392`; conditional | that packet (paper) | (4) is for retained vectors at a fixed stop; `limits.md` §1 goes to the microscopic words. No Lean. Not needed if the trajectory has mass 0 | D01 |

**#1787 against `FilledCells`** (draft, head `c649356c5`, `mass_gap_u04_actual_ward_gram_20261230`; upstream U04 owns it; read, not compiled by us). It proves in Lean
an exact square of the undivided integral of ordered gluino rows as a determinant, also when the vacuum of a link field is 0. From **one open input**, the trace
estimate `PowerProfile` (or `SlotSource`) with constants uniform in cutoff and period, `many_rows` bounds every ordered word of at most `k₀` rows per cell, each of
physical length at most `L`, by a constant to the power of the number of cells, divided by the vacuum.
- **This route is closed.** `mass_gap_u04_spectral_pressure_obstruction_20261230` (merged, conditional) shows that the uniform trace estimate fails on this trajectory. The
  tests of that argument read the whole link field. The test functions of `FilledCells` and `FilledNumerator` are fixed smooth functions with bounded derivatives and separated
  supports and cannot see the link field, so the leaf itself is not refuted.
- *What would have followed from the trace estimate:* the vacuum integral is positive on each lattice; and the bound of `FilledCells` for words of **linear** gluino rows.
  Take `u = log` of the vacuum: then `VacuumLower u` is trivial and the bound is `FilledNumerator` for such words.
- *No label of ours is such a word.* One gluino is not gauge invariant, so each label in `D.G` has at least two gluinos, or clovers, or both. No instance of `FilledNumerator`
  follows directly, except the empty word, which is trivial for this `u`.
- *What stays of `FilledNumerator`:* (i) two or more gluinos at one site. As a sum of products of rows at single sites, a bilinear has a total charge of order
  `a⁻⁴`, so the cancellations of the renormalization are needed. (ii) Clovers: their size `a⁻²` is not bounded on all link fields, so one needs their moments
  in the positive weight of #1787. (iii) The field dictionary for `D.R` and `D.z`. (iv) The contact terms, see below.
- *What stays of `VacuumLower`* for the scalar `u` of the notes: the trace estimate compares the vacuum with the positive integral `Z_a`; a lower bound
  `Z_a ≥ exp(u - C cells)` is a separate statement. It is easier in one point: the integrand of `Z_a` is positive and has no zero modes.

The names with `O` are about the ordered fields of the notes; the plain versions without `O` follow from them and `Ordered.Contact` (`Ordered/Root.lean`, `plain_of_ordered`).

The estimates behind B4 to B7, one by one: `INPUTS.md`. B5 is no longer a leaf: for a free `u` it is empty (`Model.vacuumLower_free`), and the two steps for some `u` say the same as `FilledCells` (`Model.filled_iff`).

Not wanted for these two bounds: upstream's U09, and any estimate of the difference of two flag histories.

## Leaves of the one renormalization `P.R`

Lean: `LatticeDag/SameLimit.lean`, `LatticeDag/Renorm.lean`, namespace `LatticeDag.OneMap`. Notes are in `n1/research/overlap_adjoint_20261205/`.
Proved: a map can be made to commute exactly with the four lattice reflections and with fermion parity, for all dimensions, and the plain and the ordered map can be made together (`exists_levels`).

| leaf | what to show | paper proof | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `ReflectedIntegral` | On each finite lattice the reflected word in the opposite order has the complex conjugate correlation function, for the overlap operator with the antiperiodic seam | `overlap_schedule_reflection_dec26.md` §5 before (13); `overlap_antiperiodic_hierarchy_dec25.md` §4 | none | a finite change of variables in the links (Haar measure) and in the gluino (Berezin integral); no estimate | **upstream**: proved in Lean in [#1832](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1832), not merged; its `verify.py --objects` passed here |

**`Renorm` is a choice, not a leaf.** It lists what is asked of the maps: covariant (proved possible, `exists_levels`), the same coefficients in `X.R0` and `D.R`, a scalar `D.z` that respects lattice translations,
and `plus`: at mass zero the label of the plus bilinear goes to `X.Z` times the bare bilinear (MG Twisted pair (2), "the exact identity"). The older route by one prescription for each highest dimension is no longer used, so
no leaf depends on a definition of these prescriptions. `ReflectedIntegral` is used only to show that the reflection of a null field is null.

### `Contact`: from the ordered fields of the notes to ordinary polynomials

**The gap.** The notes order each field by itself: they remove the contractions between two gluinos of one field. `Final` uses the plain polynomial. The two differ by
contractions, which depend on the link field from dimension 7 on.

**How the leaves treat it.** Six leaves about the large torus are stated for the ordered fields, as in the notes: `FilledCellsO`, `ReflectionPositiveO`, `MassComparisonO`, `ManyFieldsO`, `SeparatedWordsO`,
`EuclideanWardO`. One leaf, `Contact`, says that plain and ordered words have the same cutoff limit at each fixed period, at both masses. `plain_of_ordered` proves the plain versions from
these seven. The leaves about limits speak about the limit functions only, so they do not see the difference.

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `Contact` | words of the plain fields `P.R`, `D.R` minus words of the ordered fields tend to 0 with the cutoff, at a fixed period, uniformly in the tests, for labels in `D.G` | #1884 Theorem 3 (12), merged with [#1896](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1896), accepted conditionally on the marked estimates of November; without cells: [#1910](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1910) Theorem 2, part A (merged, accepted conditionally in #1916); positive mass: #1884 §5, conditional on D01 | `plus_contact` (one identity for the inverse of the overlap operator) | Lean; the estimates | upstream |

- *The small torus.* `PeriodicBound`, `PeriodicLimits`, `NullInP` stay about plain fields. #1910 Theorem 2 (merged, accepted conditionally in #1916) proves that there plain and ordered words have the same limits as well.
- *One choice.* `OneMap.exists_levels` proves that the plain and the ordered map can be made together: covariant, for all dimensions, with the same splitting of the labels.
- *Marked arrays:* `overlap_order_marks_dec26.md`, Propositions 1 and 2, cover arrays of each fixed order.

## Leaves of Tie, NullFields, FieldOperators, GradedLocality, LorentzRestored, FieldsInSectors

Lean: `lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean`, namespace `LatticeDag.FieldNodes`. `P : Programme`; `E : Euclid P` holds, for each
selection `s`, the correlation functions `G` at points and the adjoint, the rotations and the derivatives of labels.
Notes are in `n1/research/overlap_adjoint_20261205/`. Short names:

| short name | file | blob |
|---|---|---|
| Operators | `overlap_schedule_operators_dec26.md` | 5fdc4007b0 |
| Field equations | `overlap_schedule_field_equations_dec26.md` | 674823e519 |
| Symmetry | `overlap_schedule_symmetry_dec26.md` | 3d37f7dc1b |
| Sectors | `overlap_schedule_sectors_dec26.md` | 6796a97586 |
| Limits | `overlap_schedule_limits_dec26.md` | 6cb1cb6755 |
| Short distance | `overlap_schedule_short_distance_dec26.md` | 405ee400d2 |
| Generation | `overlap_schedule_generation_dec26.md` | 702d2bc52d |
| Translations | `overlap_schedule_translations_dec26.md` | 5f988c639d |
| Reflection | `overlap_schedule_reflection_dec26.md` | beb174559c |
| Rotations | `overlap_rotations_dec26.md` | 85f13a2f38 |
| Forward cone | `overlap_forward_cone_dec26.md` | d62c681a43 |
| Vacuum energy | `overlap_vacuum_energy_zero_dec26.md` | d87fb1310b |
| All dimensions | `overlap_fields_all_dimensions_dec25.md` | 62a2432074 |

### About the lattice limit

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `PointFunctions` | the limits have smooth kernels at different points; neighbours commute or anticommute | Operators Lemma 2 (b), (24), (25) | `actualNativeRow_locality` (5183731d6) | it commutes lattice fields; the limits of renormalized fields | nobody |
| `Translations` | invariance under all translations | Translations, Theorem (1) | `originalU06ActualTransport851` | lattice translations only | nobody |
| `Rotations` | covariance under Spin(4), also of the adjoint | Symmetry Prop. 1, Thm 2 (b), §9; Rotations | `originalRNMultiplierRep851` (dab7a7357) | the representation is a hypothesis there | nobody |
| `Derivatives` | the derivative of a renormalized field is a renormalized field | Field equations Cor. 1 | none | all; the note needs fields normalized at a small scale (§5), which depends on the dimension; one `P.R` for all dimensions is in **no note** | nobody |
| `ReflectionPositivity` | positivity, reality and boundedness for words of fields, with an adjoint on labels | Limits Thm in §1, §5 (11); Translations (10); Operators §1; Reflection | `OriginalU05OSGramLimit851` | words of links and gluinos there, not `P.R.field` | upstream U05 |
| `ManyFieldsO` | k separated fields of the notes, at mass 0, are bounded by one factor for each field and one for the volume, in norms without weight. Stronger than `FilledCells` in the power of the distance | Operators Prop. 1 (11) | none | all | nobody |
| `Chessboard` | `ManyFields`, with reflection positivity on the torus and the grid, all at mass 0, gives the bound of one field between two states; `MassComparison` carries it to `P.R`. The cyclic translations of cells are the leaf `SeamTranslation`. All premises are in the statement, so it can be proved for every programme; no renormalization group | Operators Lemma 1 (17), Prop. 2 (18), Thm 1 (1); Limits §4 | `OriginalU05OSContractionScalar851`; `Chess.one_cell` here has the step for one cell | the step for one abstract contraction only | claimed by upstream on #1686 |
| `FreeLimitLevel` (no hypothesis any more: `null_from_sectors` gives `NullFields` from `SectorFreeLimit`, whose paper proof uses it) | at short distance the fields of the notes at a small scale (sums of labels on derivatives of the test function), rescaled by their canonical dimension up to a small power, have independent two-point functions, as in the free theory | Short distance Thm 1 (9); Field equations Lemma 1 | none | all; `freeLimit_of_level` turns it into the form that the nodes use | nobody |
| `FieldEquations` | up to each dimension there are at least as many null fields as in the free theory | Field equations Thm 1 | `free_rank_seven` (#1957), `free_rank_all` (#2121) | follows from `ShortDistanceFrame` and the count of #2121 (`LatticeOpen.equations_of_frame`), so it is no separate leaf in the open package. The estimate of the note is needed for that frame, whose proof must not use this theorem | nobody |

### Closed: from Euclidean functions to operators (no lattice)

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `WordSpace` | the Hilbert space of words at positive times | Operators §1; Generation §1 | `originalU05OSCompletion851` (3341582b6) | the form on words of fields as input; short | **proved in Lean by us** in [#1908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1908), not merged |
| `PoincareAction` | the Poincaré group acts, invariant vacuum, spectrum in the forward cone | Generation Cor. 2; Forward cone Thm 2; Symmetry Thm 4 (b) | `originalU05ConeBandsAssemble851` (ae5e567dc), `originalRNMultiplierRep851` | cone bands and multiplier are hypotheses; no Euclidean rotations | proved on `main` |
| `RealTimeFields` | fields as operators at real time with energy bounds; null labels give zero | Operators Thms 1, 2, (1)-(5) | `originalU06ActualSmear_adjoint851` (59425a255) | one bounded observable only | **proved in Lean by us** in [#1908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1908), not merged |
| `CovariantCyclic` | the Lorentz group moves the fields; local vectors are dense in the norm (all powers of the energy follow, #1762) | Operators Thm 3 (a) (6), (c) | `originalRNMultiplierRep851` | no fields there | **proved in Lean by us** in [#1908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1908), not merged |
| `TubeContinuation` | vacuum expectation values continue to the tube, with values `G` at Euclidean points | Operators §6 (26), Thm 3 (c) | `LatticeGap.continues_unique` (ours) | existence | **proved in Lean by us** in [#1908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1908), not merged |
| `Swap` | two neighbours at spacelike distance can be exchanged in vacuum expectation values | Operators Thm 3 (b), set (27) | `actualRNGraphLaw_local` (66d5dbeea) | it assumes that the bounded operators commute | **proved in Lean by us** in [#1908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1908), not merged |

### About the sectors

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `SectorFreeLimit` | the same in almost every sector | Sectors §6, proof of Thm 5, (14); two steps are ours, see the docstring | `mass_gap_h1_native_point_transfer_20261228/SelectedSectors.lean` | no statement there that fields are not zero | **upstream**: writes the reduction to two limits (the mean and the variance of the averaged product) in Lean ([#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686)); the two limits are the core |

For the owner of `SelectedSector`: `LatticeGap/ValueSquared.lean` (proved, ours) may be useful for the scalar square.

Not leaves: `Chosen` is a choice of `P.limit`, always possible (`exists_chosen`). `Charges.MixtureInjective` is proved here from the leaves
(`mixtureInjective_of_leaves`), without `StressTranslates`, `FieldsInSectors` or `Disintegration`, so there is no circle.

## Leaves of Supercharges, CurrentMultiplet, AnomalyNonzero, StressTranslates

Lean: `lattice_gap_dag_20261229/LatticeDag/Charges.lean`, namespace `LatticeDag.Charges`. `T` is `(P.limit s).T`. All leaves
assume `EnergyZero T`. Notes are in `n1/research/overlap_adjoint_20261205/`, with blob.
Every row whose source is the older functional (Algebra, Action, Witness) also needs the transfer in
`overlap_schedule_older_fields_dec26.md` (9619a59c52), Theorem 2 (10) and Corollaries 2, 3.

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `ChargeScale` | `a > 0`; the charges raise the dimension by 1/2 | `overlap_schedule_symmetry_dec26.md` (3d37f7dc1b) Thm 1, §1; `overlap_supercharge_action_dec25.md` (407b0cef3c) Thm 4 | `originalU11RawFluxFromActual851` | fluxes at a cutoff, open hypothesis; the limit | nobody |
| `LabelAlgebra` | the supersymmetry algebra as equations between labels | Symmetry Thm 2 (c), (5); `overlap_supercharge_algebra_dec25.md` (5d6e73239b) Thm 4 Step 1 | `GoT.Proof.LabelAlgebra` | starts from the operator algebra and injectivity | nobody |
| `ChargeSpin` | the charges on labels are spinors of SL(2)×SL(2) | Symmetry Thm 2 (b), (c); `overlap_schedule_operators_dec26.md` (5fdc4007b0) Thm 3 (a) | `GoT.Proof.RotationCovariance` | assumes `SYM` | nobody |
| `ChargeAction` | the charges on the Hilbert space: adjoints, vacuum, action on each field | Operators Thm 4 (a), (8); Symmetry Thm 2 (a), (3), Thm 4 (a), (7) | `LatticeGap.U11.charges` | its operators are not identified with `T.Q`; its hypothesis is open | nobody for the whole leaf; #1749 (merged, `overlap_vacuum_recovery_20261230`) proves that the charges kill the vacuum, from the other clauses; #1718 (merged) goes on from it: it assumes the action on one label |
| `ChiralLabels` | dimension and spin of φ, φ̄, R; `Q̄φ = 0 = Qφ̄` | Algebra Lemma 2 (13), Thm 5; Symmetry Thm 2 (b) | `ActualRawPointMultiplet` | raw point fields at a cutoff, not the limit | nobody |
| `CurrentVariations` | variations of R, J, J̄ and the two gamma traces | Algebra Thm 2 (17) | `stressFromCurrent.blocks` | currents are given there; no limit | nobody |
| `Reflection` | the adjoint exchanges φ, φ̄ and the spin-3/2 parts of J, J̄; Θ is real | `overlap_stress_generators_dec26.md` (fab02bb685) Lemma 1 (b); Operators Thm 2; `overlap_schedule_sectors_dec26.md` (6796a97586) after Thm 4; `mass_gap_20261227/gap_sector_dec27.md` (83446d92ef) §1 | none | all | nobody |
| `PowerDecay` | without an anomaly `⟨φφ̄⟩` at distance r is `O(r^{2+c})` smeared, `c > 0` | Algebra Lemma 3 (24), Prop 1 (27), proof of Thm 3 (30), (31) | `MultipletChart.anomaly_nonzero` | it reads the conclusion off a structure field | nobody |
| `LogLower` | `⟨φφ̄⟩` smeared at distance r is `b r²/(log r)²`, `b ≠ 0` | `overlap_running_witness_dec25.md` (fc25eb5e0e) Thm 2 (19), first line | none | all | nobody |
| `WardAtRealTime` (closed: no lattice) | if in the Euclidean functional the flux of an odd conserved current around a field is the varied field, then at real time the commutator of its localized charge with the field is the varied field | OA `overlap_locality_dec26.md` Theorem 2 (5) with (6) of its proof; Operators Thm 4 (b) (9) | `actualRNGraphLaw_local` | locality only; the limit of Euclidean slices to real time, for words of any length | proved in Lean by upstream, PR to follow |

Of the smaller leaves in [SPLITS.md](SPLITS.md), `RSquareHalf` is not needed for `Final` since #2414 (`ChargeSquare.final_of_massless_seven`); the definition and the older roots stay.
Of the leaves above, `FilledCellsO` is not needed since #2463 (`FixedWords.final_of_massless_seven`), and of `Contact` the weaker `ContactIsLowerN` is enough at mass 0. Since #2844 (`NativeStages.final_of_massless_stages`) `ReflectionPositiveO` and the contact estimates are needed only from a period that may depend on the weight of the labels (`NativeWindow.ZeroTests` at mass 0, `BoundedTests` with a small mass). The definitions and the older roots stay.
Weaker estimates stand in place of these: `PeriodicTests.Pointwise` for `PeriodicEstimate` (#2510), `MagneticVacuum.Signal` for `TwistedPair` (#2528),
and `FirstPeriod.PointFloor` for `SmallBoxes` and `ScalarShift` (#2545, `FirstPeriod.final_of_massless_six`), the exchange for `OnePoint`. `PointFloor` is still an estimate. Its only proof in the notes goes through the scalar comparison and the first boxes. The definitions and the older roots stay.
`CouplingRate` is not needed since #2558 (`RealSlopes.final_of_massless_five`). `PartitionSize` (holomorphy and bound) stands there in place of `PartitionBound`.
Since #2591 and #2620 (`VacuumShare.final_of_massless_share`) `TrialShift.Narrow` stands in place of `CouplingShift`, `VacuumShare.Visible` in place of `TwistBound`, `VacuumShare.LateFloor` in place of `PointFloor` and `VacuumShare.WeightedSign` in place of `EnergyNonneg`.
Each follows from the older one together with the data (`TrialShift.of_five`, `VacuumShare.of_localfive`) and is still an estimate. The count is the same.
Since #2651 and #2673 (`SparseRunning.final_of_massless_sparse`) `PressureRatio.Comparison` and `PressureRatio.AtScaleSign`, with the same weights `u`, stand in place of `Visible` and `WeightedSign`, and `SparseRunning.NativePair` in place of `Decay.RunningWitness`.
The older estimates imply the new ones (`PressureRatio.of_share`, `SparseRunning.original_pair`). These too are estimates without a proof, and the count is the same. A proof of `NativePair` must not use a nonzero anomaly coefficient or that the trace is not zero, and `ShortDistanceFrame` must not be proved from the result.
Since #2691 (`ChargedWave.final_of_massless_wave`) `ChargedWave.Pair` stands in place of `NativePair`: the two labels may be any two combinations of `φ` and `φ̄`. `NativePair` implies it (`ChargedWave.from_pair`). It is an estimate without a proof, the count is the same, and the two rules hold for it too. `MarkedProduct.Original` (#2696) is a stronger, sufficient input and no leaf.

Since #2732 (`TraceSpin.final_of_massless_triple`, with #2718) `TraceSpin.ThreeMultiplet` stands in place of `HalfMultiplet`: three local equations, for `δ̄ φ`, `δ R` and `δ̄ J`. `HalfMultiplet` implies them. The equation for the trace of `J` and the laws of the scalar and the vector are theorems. The three equations have no proof, and the count is the same. Their proof must not use these theorems, the mixed algebra or the charge square. `LatticeRotations`, `ShortDistanceFrame`, `SectorFreeLimit` and `StressWard` must be proved without the two laws and without the equation for the trace.

Since #2746 (`AxialCurrent.final_of_massless_dotted`) `AxialCurrent.TwoMultiplet` stands in place of `ThreeMultiplet`: `J` has dimension at most 7/2, and two local equations, for `δ̄ φ` and `δ̄ J`. `ThreeMultiplet` implies it, given the dimensions of the names. The equation for `δ R` is a theorem, which takes the nonvanishing from `Pair`. The two equations have no proof, and the count is the same. A proof of `Pair`, `ShortDistanceFrame`, `StressWard`, `LatticeRotations` or the two equations must use neither the equation for `δ R` nor the one for the trace.

Since #2758 and #2771 (`FrameRotations.final_of_massless_staged`) two leaves are exchanged. `ChiralAlignment.Input` stands in place of `TwoMultiplet`: the equation for `δ̄ φ` is replaced by a test of the lattice flux with fixed probes (`Calibrated`). `FrameRotations.Staged` stands in place of `ShortDistanceFrame`: first the comparison of two fixed rotations, without a charge, then the rest of the frame with the facts `Available` about the charge as a premise. Neither has a proof, and the count is the same. A proof of the first part must not use `Q₀² = 0`; one of the second part may use of the charges exactly `Available`. No proof of a part of `Staged`, of `Calibrated`, `Registered`, `Pair`, `StressWard` or `LatticeRotations` may use the equations for `δ̄ φ`, `δ R` or the trace, or the laws of the scalar and the vector.

Since #2780 `LatticeCharacter.ChargeTwo` stood in place of `LatticeCharge`: the same for one given quarter turn of the labels, `lQuarter`. Neither is on the list any more. `IndexRoot.final_of_massless_index` ([`lattice_gap_index_root_20270101`](../lattice_gap_index_root_20270101)), and with it the present root of #2844, takes the charge from the index theorem, a theorem on finite lattices, and from the condition `turn` on the renormalization at mass 0 (`NullTwist.exteriorTest`, #2820: the lattice fields of the parts with a fixed charge turn correctly in the exterior algebra of the letters). That condition is not proved; it stands with the other conditions in the README of the open package. A proof of it must not use `charge_at`, `previous` or anything derived from the character (the neutrality of the exact terms, the ring relation, the gap).

Not leaves any more: `ChargeWitness`, by `ChargeWitness.chargeWitness_of_ward` from `EuclideanWardO`, `OddCurrents` and `WardAtRealTime`; `CurrentConserved` and both traces, by `TraceBalance.derive` and `TraceBalance.conserved` of #1743 (merged), application `conserved_of_leaves`; `MixtureInjective`, by `FieldNodes.mixtureInjective_of_leaves`.

## Wanted: leaves of `Curl`, `RotationsOnCohomology`, `Expansion`, `Ring`

Lean: `LatticeDag/Ring.lean`, namespace `LatticeDag.Ring`. `T` is a limit theory `(P.limit s).T` with vacuum energy zero.
OA = `n1/research/overlap_adjoint_20261205`. Files: Curl = `overlap_curl_identity_dec27.md` (blob f37f07a1),
Symmetry = `overlap_schedule_symmetry_dec26.md` (3d37f7dc), Expansion = `overlap_schedule_expansion_dec27.md` (d30933e9),
Energy = `overlap_schedule_expansion_operators_dec27.md` (f372b946), Operators = `overlap_schedule_operators_dec26.md` (5fdc4007),
Ring = `overlap_chiral_ring_relation_dec27.md` (4629843c), Charge = `overlap_schedule_charge_equivariance_dec27.md` (774f7d19).

| Lean name | one sentence | paper proof | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `SpinTable` | Type (0,1) occurs at most once up to dimension 4, and a highest (0,3/2) vector of dimension 7/2 has nonzero `Q̄_+` variation. | Curl §1, proof of (c); Symmetry, Theorem 3 (a), (c); checker of Curl | `CommonRing.CurlLine` | its fields `mult`, `first`, `top` are assumptions; needs the count of labels modulo null fields | nobody |
| `SquareNotClosed` | If the anomaly is not zero, `Q̄_- B ≠ 0` for each nonzero left scalar `B` of dimension 4 and right weight 2. | Curl, Theorem 1 (a), (b), §§2-5 | `CommonRing.ThinShell`, `ThinSignal`, `ThinScale` | detector, change of frame and nonzero coefficient for the fields of `T` | nobody |
| `InfinitesimalExact` | The derivative at zero of the left rotations `up t`, `lo t` of a closed label is `Q̄_-` of a label one half lower in dimension. | Ring, Theorem 1 (a), §§2-4 | `XuGap.RotationCollision.RotationShell.point_rotation` | the shell, its Ward identities and its remainder for the fields of `T` | nobody |
| `EuclideanExpansion` | Two fields at short Euclidean distance are, to each order, a number plus one field beside all separated words, with covariant, continuous, power-bounded coefficients; and the remainder is bounded between powers of `1+H` on the time-zero plane. | Expansion, Theorem 1 (2), (26), Proposition 3; Energy (20), Theorem 2 (4)-(6) | `CommonRing.ShortExpansion`, `WindowExpansion` | expansion at points from the actual theory; covariance | nobody |
| `NeutralExact` | There is a charge modulo four, and a closed neutral scalar of dimension at most 6 is `Q̄_-` of a left scalar of right weight one half. | Charge §4; Ring, Theorem 1 (b), §5, and Theorem 2 | `CommonRing.NeutralShell.exactness` | ranks and coefficients are assumptions there | nobody; same content as `Xi.ChargeFour`, prove once |
| `AverageClosed` | In every theory with nine stated properties the invariant part of the `φφ` coefficient has a `Q̄_-` variation that is small like a power of the distance. | Ring §6 "Variation"; Symmetry (3) | `GoT.Proof.ExpansionCompatible` | closed; average over rotations | claimed by us |

Not leaves: `NeutralExpansion` is proved from `EuclideanExpansion` (`Neutral/Root.lean`). `PairConstant` is proved (`PairConstant.lean`). `Ring.LabelAlgebra` follows from `ChargeScale`, `Charges.LabelAlgebra`, `ChargeSpin` (`labelRules`). `MixtureInjective` (used for `AverageClosed`) follows from the field
leaves (`FieldNodes.mixtureInjective_of_leaves`).

## Wanted: 12 lemmas for `Disintegration`, `SectorExpansion`, `SectorContinuation`

Lean: `n1/research/lattice_gap_dag_20261229/LatticeDag/SectorNodes.lean`, namespace `LatticeDag.Sectors`.
SECTORS = `lattice_gap_statement_20261229/SECTORS.md`, blob 01a31e373. OA = `overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md`, blob 6796a9758.
R3 = `.local/lat/review/gemini3/REPORT.md`, section A2: a paper proof of `Disintegration` for any `Theory`. It was written by an AI and read once;
it is not a published source.
"Mixture": a theory with many vacua. "Sector": one of its parts, with one vacuum.

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `LorentzFixed` | A vector fixed by the translations is fixed by the Lorentz group. | OA Theorem 1, §2; from real time to Euclidean words: R3 step 2 only | `actualCommonLorentz_extension` | it assumes this (`hFix`); the OA proof starts from Euclidean words, we have a real-time `Theory`. The reviewer gives the step in outline: continue to Euclidean points, rotate by 2π | U10; announced by us on #1686 |
| `CentralMeasure` | The projections of the commutant form a measure on a standard space, and `Ω` generates all vacua under them. | OA Theorem 2 (a), (b); §4 (12); R3 steps 1, 3, 4 | `actualCommonGraph_exactAbelian`, `actualCommonCenterPVM_exists` | both are for upstream's selected graph; needed for each `Theory` | U10; proved in Lean by us, branch `work/central-measure-20261230` |
| `SectorFibres` | For almost every point a sector with fields, energy bounds and covariance, with the right mean values. Not asked: the cone, the Lorentz invariance of the vacuum, density in the energy norms. | OA Theorem 3 (4), (a); R3 steps 4 to 6 | `mass_gap_u10_actual_RN_selected_typed_sector_dec29` | the relations of the sector are its inputs | U10; proved in Lean by us, branch `work/sector-fibres-20261230` |
| `SectorCharges` | Almost every sector has the supercharges. That they annihilate the vacuum is not asked. | OA Theorem 3 (b); R3 step 6 | `mass_gap_supercharge_domains_and_uniform_sectors_20261229` | done there for noninteracting shells only | proved in Lean by upstream, #1951 |
| `SectorVacuum` | Almost every sector has one vacuum. The Lorentz invariance of the vacuum is not a premise; it is proved from this leaf. | OA Theorem 3 (c), §4 (12); R3 steps 4, 6 | `mass_gap_u10_actual_RN_groundcut_primitive_20261229` | the vacuum projection of the fibre is an input | **upstream**: proved in Lean in [#1941](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1941), not merged |
| `Localization` | The scalar product over a set of sectors comes from one operator that commutes with energy and fields. | SECTORS Lemma 2 | `actualCommonGraph_exactAbelian` | it does not start from a given decomposition | **upstream**: proved in Lean in [#1869](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1869), not merged |
| `ProductsConverge` | The product of two fields has a limit at two different points of one time, as a form, continuous in the points. | SECTORS Lemma 4 (a) | `GoT.Proof.PointField` | products; use of locality | **upstream**: proved in Lean in [#1876](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1876), not merged; its `verify.py --objects` passed here |
| `FieldAtPoint` | One field at a point is a form on smooth vectors. | SECTORS Lemma 4 (b) | `GoT.Proof.PointField` | it is stated for `SYM T`; only bound, spectrum and translations are used | **upstream**: proved in Lean in [#1861](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1861), not merged; its `verify.py --objects` passed here |
| `LimitFormBounded` | A limit of energy-bounded forms is energy-bounded. | SECTORS §3.3, step 1 | `banach_steinhaus` (Mathlib) | the Fréchet space of smooth vectors; from continuity in each variable to joint continuity (Baire) | **upstream**: proved in Lean in [#1857](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1857), not merged; its `verify.py --objects` passed here |
| `JointSmearing` | A product of smeared fields on `Ω` is one continuous map of a test function of all points. | **no paper proof in the notes**; upstream wrote a [proof plan](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8207695077) (kernel theorem, quoted in SECTORS §4.1) | `Fields.field_bound` | the kernel theorem for Schwartz functions | **upstream**: proved in Lean in [#1833](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1833), not merged; its `verify.py --objects` passed here |
| `ProductsDense` | Products of compactly supported test functions are total in the Schwartz functions of `k` points. | **no paper proof in the notes**; upstream wrote a [proof plan](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8207695077) (quoted in SECTORS §4.1) | none | all of it | **upstream**: proved in Lean in [#1833](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1833), not merged; its `verify.py --objects` passed here |
| `TubeFunction` | The vacuum function in the tube, and its Euclidean integral as the distribution at a test function `Ψ f` that is the same for all theories. | SECTORS §4.1, Lemma 5 | `GoT.Lib.Lorentz` | the function in the tube | **proved in Lean by us** in [#1908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1908), not merged |

For the author of `SelectedSector` (U18): `LatticeGap.ValueSquared` is proved in `LatticeGap/ValueSquared.lean` and may replace the scalar square step.

## Leaves of PairSaturation, PlusField, PeriodicFunctional, AuxiliaryTransfer, EuclideanSymmetry

Lean: `lattice_gap_dag_20261229/LatticeDag/`, files `Xi.lean`, `XiTransfer.lean`, `XiSymmetry.lean`, namespace `LatticeDag.Xi`.
A is the large antiperiodic torus with the mass and the renormalization `P.R`. P is the small fixed torus of side `X.d` with 't Hooft
flux, mass 0 and the renormalization `X.R0`. `X.Z` is the scalar in front of the bare plus bilinear.
`OA` is `n1/research/overlap_adjoint_20261205`, `MG` is `n1/research/mass_gap_20261227`. Notes: MG Twisted pair (`gap_twisted_pair_dec27.md`,
blob 0f4334c0), MG Periodic functional (`gap_periodic_functional_dec27.md`, blob 5b97cfa5), MG Nonvanishing.
`TwoPointIsXi` is proved (`Pair.twoPointIsXi` in `XiPair.lean`) and has no leaf. No leaf compares the masses of A here: `MassZero` is proved from `MassComparisonO` and `Contact`
(`Ordered.near_massZero`, `Ordered.massZero_of_near`). No leaf speaks about the bare plus bilinear beside renormalized fields: by MG Twisted pair (2) the bilinear times `X.Z` **is** the field of one label, exactly, on each lattice.
This is the clause `plus` of the choice `OneMap.Renorm`, and `Xi.pair_of_exact` proves that the pair of bilinears is the pair of this field in P.

### About the lattices (`Xi.lean`, `XiSymmetry.lean`)

| Lean name | Task | Paper source | Closest merged theorem | What is missing | Who |
|---|---|---|---|---|---|
| `TwistedPair` | Show that the vacuum integral of P has positive real part and that the integral of the pair of plus bilinears is at least `c > 0` times it, `c` independent of period and cutoff. No upper bound is needed | MG Twisted pair (4); conditional on the November estimates | `physical_response` (#1700): positive vacuum and a positive floor of the pair for fixed physical tests; `held_ratio` (25f786f01) | one constant for all periods and cutoffs (the floor of #1700 may tend to 0); the identification of their P, tests and scalar with ours; `held_ratio` assumes its inputs | upstream U14, U15: #1700, #1687, #1491 |
| `PeriodicBound` | Bound the separated correlation functions of P with finitely many derivatives of the tests, uniformly in the period | OA Schedule limits §4 (8); MG Periodic functional §3 with (1), (4), (5) | `actual_ordered_centered_quotient` (3b47cb135) | it takes the bound as a hypothesis | upstream U16 |
| `PeriodicLimits` | Choose cutoffs and periods along which all separated words of A and of P converge | OA Schedule limits §4 (8) for the words of A that are not ordered in time; MG Periodic functional §1 assertion 1, §3 | `bounded_complex_tests` (2b7858abb), applied in `Map/PeriodicExtraction.lean` | from countably many words to all; for P from `PeriodicBound`, `Periodic.corr_label`, `Periodic.corr_test` | upstream U16 |
| `PeriodicLocal` | Show for the limit of P: derivative of a field, translations, moving a test by a period; the first has the premises `SeparatedWords`, `Derivatives`, `MassZero`, `NullInP` | OA Field equations Corollary 1 with the choice of #1905, then MG Periodic functional §4; the others: §1, §3 | `PeriodicRows.descend` | it assumes the rows; the approximation of translations by lattice steps | upstream U16 |
| `NullInP` | Show that a label with zero limit in A has zero limit in P | MG Periodic functional §1 assertion 2, §4 (7); assumed in `periodic.md` (`b5088c37`, #1767) | `PeriodicRows.descend`, `actual_ordered_centered_quotient` | field equations with small remainders are assumed | upstream U16 |
| `SameExpansion` | Show that A and P have the same expansion of a pair at short distance, with the same field and number | MG Periodic functional §1 assertion 3, §5 (9)-(11) | none for (9) | all | upstream U16 |
| `SeparatedWordsO` | Show that words of A with disjoint supports converge to the integrals of the point functions, also if not ordered in time. Premises: `Choice`, `BoxFlux` | OA Schedule operators Lemma 2 (b) (24), (25); OA Schedule limits §1 | `actualNativeRow_locality` | the limit | nobody |
| `EuclideanWardO` | Show in A that the flux of a supercurrent around a field is its variation. (That the total variation of a word is zero is proved: `total_of_chargeAction`.) | OA Schedule symmetry Lemma 1 (a), Theorem 1 | `originalU11RawFluxFromActual851` | the limit of the raw fluxes | upstream #1665, #1718, parts at a cutoff |

Satisfiable because:

- `TwistedPair` (not needed for `Final` since #2528, `MagneticVacuum.Signal` instead; the definition and the older roots stay): the note proves more, with an upper bound, for the intended `Z`. `c` comes before the period and the cutoff. The four plus zero modes give a pair of positive sign, and the vacuum is positive. The tests `X.f`, `X.g` are fixed.
- `PeriodicBound`: the words are divided by the vacuum, so its lower bound relative to the numerators is a part of this leaf. The constants depend on the labels and on the compact sets, not on the period or the tests. The premise makes the supports disjoint on the torus, also across a period. No test in contact.
- `PeriodicLimits`: compactness, for a countable dense set of tests and a countable spanning set of labels, with a diagonal choice. It is a statement "there are `q`, `e`". The pair of plus bilinears is one of these words.
- `PeriodicLocal`: `v` in `period` is a multiple of `d`, a symmetry of P for gauge-invariant fields (the spin structure of P is periodic). `translate` moves all tests together. All tests stay disjoint in the cube.
- `NullInP`: true for large periods only (#1910), as `Tiny` says. the zero label satisfies it. For others the field equation holds in A and P with the same coefficients and remainders that go to zero. It includes the one-point function: the mean of a null field is the same in A and P in the limit.
- `SameExpansion`: a free field satisfies it with `D = 0` or a Wick product. `r` is the sequence of spacings; `D` is chosen after the profiles and before the words, as in the node. `ω`, `ν` are determined by the premises on the words that occur, since `read` is onto.
- `SeparatedWords`: a Gaussian field has these kernels. Only disjoint supports. See the doubt about equal times in `REPORT.md`.
- `EuclideanWard`: the free supersymmetric multiplet satisfies it. `F = 1` near `g` and its support avoids the other tests, so no other contact term enters. Zero energy removes the constant contact of `J̄` around `J`.

### About an arbitrary theory (`XiTransfer.lean`)

They do not mention the lattice. All follow MG Nonvanishing; nobody owns them.

| Lean name | Task | Paper source | Closest merged theorem | What is missing | Who |
|---|---|---|---|---|---|
| `ConstantPair` | A bilinear functional of tests that is bounded and vanishes on derivatives is a constant times the two integrals | standard; used in §2 (6) | none | Mathlib has no such lemma for distributions | **upstream**: proved in Lean in [#1849](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1849), not merged; its `verify.py --objects` passed here |
| `LocalWard` | The Ward identity of `Q̄_-` near one field holds in P, from the common expansion | §1 (2)-(4) | `actual_rotated_scalar_equal` (958d1cada) | the identity in the limit | **upstream**: proved in Lean in [#1898](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1898), not merged; its `verify.py --objects` passed here |
| `TorusSum` | A conserved odd current with local Ward identity has zero total variation on the torus | §1 (5) | `SeparatedVariation.periodic` (871fd006d) | partition of unity on the torus | **upstream**: proved in Lean in [#1852](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1852), not merged; its `verify.py --objects` passed here |
| `ShellLimit` | With radial profiles the coefficient of `φφ` becomes invariant under rotations and the charge modulo four, and closed under `Q̄_-` | §3 (8), (9) | `PeriodicRows.periodic_from_null` | the limit argument | **upstream**: proved in Lean in [#1898](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1898), not merged; its `verify.py --objects` passed here |

Satisfiable because:

- `ConstantPair`: the pairs `(x, y)` in `Q × Q` with `x - y` not in the countable closed set `Z` form a connected set in dimension four, so a distribution with zero derivatives is one constant. `B f g = c ∫f ∫g` is a nonzero model.
- `LocalWard`: the current has dimension 7, the field `m`, the coefficient `m + 1` (in halves). The error is a power 9/10 of the scale and goes to zero. Finitely many words of A separate the finite-dimensional space of coefficients, so they are identified in A and used in P.
- `TorusSum`: `Periodic` moves pieces of a partition of unity into the cube, conservation removes the flux away from the fields, and the signs agree because `J` and `δ` are odd. For the empty word both sides are zero. A free massive multiplet on a torus with periodic spin should satisfy it; not checked.
- `ShellLimit`: `φ` is a scalar of charge two, so `φφ` has charge zero modulo four, and the profiles are radial: the left side is invariant. `Q̄_-` annihilates `φ`, and the total variation of a word is zero, so the coefficient is closed in the limit. Only finite-dimensional spaces of dimension 12 and 13 occur.

## Leaves of VacuumEnergyZero

Lean: `lattice_gap_dag_20261229/LatticeDag/Energy.lean`, namespace `LatticeDag.Energy`. `Z_A` is the partition function of the
lattice theory; `Z_P` is the one with periodic spin and a 't Hooft twist (`LatticeGap.Magnetic.vacuum`). Both are at gluino mass 0.
`e` is the energy density. Notes are in `n1/research/overlap_adjoint_20261205/`. Short names:

| short name | file | blob |
|---|---|---|
| Vacuum energy | `overlap_vacuum_energy_zero_dec26.md` | d87fb1310b |
| Trace | `overlap_trace_action_dec26.md` | 284a9a4bed |
| Algebra | `overlap_supercharge_algebra_dec25.md` | 5d6e73239b |
| Sign | `overlap_vacuum_energy_sign_dec25.md` | 34a5280c8d |
| Older fields | `overlap_schedule_older_fields_dec26.md` | 9619a59c52 |
| Symmetry | `overlap_schedule_symmetry_dec26.md` | 3d37f7dc1b |
| Both deletions | `overlap_composite_contacts_dec25.md` | 02e29204ef |
| Stress | `overlap_integrated_stress_generators_dec26.md` | e14c109aed |
| Gap application | `overlap_gap_application_dec27.md` | 73c0755ff6 |

### About the partition functions: `Energy/Family.lean`

`familyLeaves_of_core` proves from these eleven leaves what `choice_of_leaves` needs (`BoxLimits`, `LargeDeficits`, `EnergySign`, `RatioVolume`), for almost every coupling of a slightly shorter interval. The first eight are
about one `S : Disk fam`: the scalar taken out of `Z_A`, `Z_P` and the continuations to a complex disk of couplings, those of the notes. They must be proved for one and the same `S`.

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `PartitionSize` | `Z_A`, `Z_P` are holomorphic in the coupling and at most `e^{M V}`, uniformly | First boxes (1); Vacuum energy Lemma 1 (b) | the division notes of U05 | Lean; for P the note did not go through the packets again (§8) | U05 |
| `OnePoint` | for each lattice one real coupling with `Z_A >= e^{-A V}` | Division periods (3) | as before | Lean | U05 |
| `TwistBound` | at a fixed period `Z_P <= Z_A` in the limit | Vacuum energy Lemma 2 | none | Lean | nobody; not needed for `Final` since #2620, now `PressureRatio.Comparison` instead; the definition and the older roots stay |
| `SmallBoxes` | in the first `k` boxes `Z_P >= e^{-A}` | Vacuum energy Lemma 3 | none | Lean | nobody; not needed for `Final` since #2545, `PointFloor` instead; the definition and the older roots stay |
| `CouplingRate` | the bare coupling is holomorphic with bounded derivative | Occupied trajectory (4), (6) | `mass_gap_u03_actual_overlap_fitted_trajectory_20261229`: the fit as a complex contraction. By its README the correction of the finer scales is an input | we did not compare its theorems with this leaf | U03; not needed for `Final` since #2558; the definition and the older roots stay |
| `TwoBoxes` | the lattice `(i + k, N)` at `δ` is the lattice `(i, N + K)` at a coupling `δ'` that is smaller by at most `C₁` | Vacuum energy (15), (16); Division periods §§1, 2 | `originalU05ActualRatioRecursion851` | the identity (16) is a hypothesis there | nobody; since #2591 `Narrow` stands in the list for `Final` in place of `CouplingShift` |
| `EnergyGrowth` | `\|e\| <= C_η e^{η H}`, uniformly | Vacuum energy Lemma 6 (b) | `OriginalU05AdaptiveNormalization851` | the small cells (19)-(21) | nobody; not needed for `Final` since #2368 (`SlopeSelection.final_of_massless`); the definition and the older roots stay |
| `EnergyNonneg` | at bounded deficit `e` is not negative for large periods, uniformly in the coupling | Vacuum energy Lemma 7 (22); Sign Thm 2 | `originalU05BoundedDeficitSign_ae851` | compactness with a coupling that varies with the period | nobody; not needed for `Final` since #2620, now `PressureRatio.AtScaleSign` instead; the definition and the older roots stay |
| `FluxNonneg` (finite lattice) | `Z_P >= 0` at mass 0 | Vacuum energy §1: "The Pfaffian is nonnegative" | `actualU2_original_denominator_positive` for `Z_A`; `Xi.vacuum_real` | the argument for the twisted boundary condition | nobody |
| `AnalyticMoment` (closed) | a holomorphic function with an upper bound on a disk and a lower bound at one point is rarely very small | Vacuum energy Lemma 6 (a) | `originalU05DeficitFactorSource851` | the factorization (Jensen, Blaschke, Harnack); about 300 lines | claimed by us |
| `FamilyAnalysis` (closed) | subsequences, analytic continuation, recursion in the volume | Vacuum energy §§4-7 without the estimates | `originalU05EnergyUniform_tendsto851` | about 600 lines; steps below | nobody |

Steps for `FamilyAnalysis`, checked on paper:
1. One sequence `c` such that `F`, `FP` and the derivative of `b` converge locally uniformly along `c + l K` for all periods and all `l`. Mathlib has no theorem of Montel; Taylor coefficients on a disk and a countable product of compact disks do it.
2. The limits `D`, `D^P` are analytic. `D ≠ 0` by `OnePoint`, so it has finitely many zeros on the interval. Since `0 <= D^P <= D` there, the ratio extends to an analytic `ρ`.
3. `D^P ≠ 0`: for `i < k` by `SmallBoxes`, then by `TwoBoxes` at a coupling that avoids the finitely many zeros.
4. `e = -(3/4π²) (log ρ)' / (b' V)`, `ϰ = (π²/3) b'`, `u = -V⁻¹ log ρ`.
5. `AnalyticMoment` and `EnergyGrowth` make `e` integrable, so `ρ` has no zero on the interval; the clause `slope` follows.
6. The integral of the negative part of `e` tends to 0, uniformly in `l` (`negative_small`, then by contradiction).
7. `u_{i+k}` at `δ` is `Q⁻¹ u_i` at `δ'`, so the supremum of `u_i` tends to 0.

`AnalyticMoment` is proved in Lean (PR follows), so its steps are no longer listed.

### About the fields

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `FluxFormula` | on the lattice, at one large period, the flux of `J̄` around `J` tends to `κ_i e_i t^μ ∫ g` with the cutoff; labels depend on the period and converge. The test functions are fixed before the period | Vacuum energy Lemma 4 (9)-(12), (8), (13); Trace Thm 1 (30); Algebra (23), (23b); Older fields Thm 2; Symmetry §6; assembled in OA `overlap_flux_fixed_period_dec30.md` (#1999) | `originalU05CurrentFluxTrace851` | matrix algebra only; flux and trace are hypotheses. The limit of labels that also depend on the cutoff, at a fixed period, is now written in #1999 (paper). `n.J`, `n.Jb` are defined as its limits; `n.Jb` is the reflection of `n.J`, because the vector of the reflected current is the conjugate and `U_{i,N}` commutes with the reflections (Matching §1) | nobody |
| `ConservedBeside` | `J̄` is conserved beside words with other supports, without zero energy | Symmetry Lemma 1 (a); Both deletions (7) | `overlap_current_conservation_20261230` (#1737) | it uses the charges, so zero energy | nobody |
| `FluxAtRealTime` (closed: no lattice) | the vacuum value of `{Q̄, J}` at real time is the Euclidean flux | OA `overlap_locality_dec26.md` Theorem 2 (5) with (6) of its proof; in this geometry Operators Thm 4 (b) (9). Not with the premise `e = 0` | `actualRNGraphLaw_local` | locality only; the limit of Euclidean slices to real time | **upstream**: proved in Lean in [#1933](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1933), not merged |

Proved: `FluxFormula` from `FluxFormulaHalf`, where `J̄` is the reflection of `J` (`fluxFormula_of_half`), `BoxFlux` from `FluxFormula` (`boxFlux_of_formula`), `OddCurrents` from `ConservedBeside` (`oddCurrents_of_conserved`); that the currents are odd is the condition `OddNames` on the list of names.

Not leaves: `Choice P.tr` is a condition on the trajectory; `choice_of_leaves` gives a trajectory with it. `Xi.SeparatedWords`,
`LatticeLeaves`, `ClosedLeaves` and `Chosen` are used as they are. Of these, `PointFunctions` and `Rotations` need `Choice P.tr` and
`BoxFlux P n` (zero Euclidean flux). They do not need the node, so there is no circle. The paper proof of `BoxFlux` does not use them.
