# Open leaves

Each row is one Lean proposition that is **not proved on `main`**; nine have a Lean proof in open PRs, as the last column says. Anyone may take a free one. Please write one line with its name on
[#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) before you start.

## Leaves without a paper proof

- **Three leaves have none in the notes:** `FluxAtRealTime`, `JointSmearing`, `ProductsDense`. The last two are standard facts about Schwartz functions; upstream proved them in Lean in [#1833](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1833), not merged.
- **For three more a part is not written:** `MassZero` (the clause for the plus bilinear), `PhiIsPlus` (the notes take it as the definition of `φ`; that the renormalized
  field allows this is not shown), `ReflectionPositive` (the step from the reflection plane of the note to ours).
- **For 21 leaves the paper proof does not cover labels of dimension 7 and more:** see `ContactIsLower` below, with the list. `MassZero` and `ReflectionPositive` are among them.
- Most other paper proofs about the lattice are **conditional** on the renormalization group estimates of the November manuscript, which are not proved unconditionally.

## Leaves that need no lattice estimate and have a paper proof

Closed statements about one theory, or about Euclidean functions with stated properties. No link field and no renormalization group occurs.
The order is by our estimate of the size of the Lean proof, smallest first. It comes from reading the paper proofs; nobody has tried them in Lean.

| # | leaf | paper proof | size | what helps | what is hard |
|---|---|---|---|---|---|
| 1 | `ShellLimit` | MG Nonvanishing §3 (8)-(10) | medium | finite-dimensional linear algebra; `LocalWard` uses the same separating words | the action of rotations on the expansion |
| 2 | `LocalWard` | MG Nonvanishing §1 (2)-(4) | medium | same method as `ShellLimit`: one person could take both | replacing a small sphere by a large one, in `ν` |
| 3 | `TubeFunction` | SECTORS §4.1, Lemma 5 | medium to large | `JointSmearing` is its input; uniqueness is proved (`Checks/Tube.lean`) | support of the Fourier transform of a distribution, and its Laplace transform |
| 4 | `TubeContinuation` | OA Operators §6 (26), Thm 3 (c) | large | the Laplace transform of `TubeFunction` | equality with the Euclidean functions |
| 5 | `RealTimeFields` | OA Operators Thms 1, 2, §4 | large | the paper proof is complete and explicit | unbounded operators, fields at a sharp time |
| 6 | `CovariantCyclic` | OA Operators Thm 3 (a), (c), §6 | large | `RealTimeFields` first | analytic continuation of boosts |
| 7 | `Swap` | OA Operators Thm 3 (b), §6 | large | `TubeContinuation` first | the theorem of Bargmann, Hall and Wightman is not in Mathlib |

**The same kind, but the table names an upstream packet as owner; ask there first:** `WordSpace` (U05; small), `PoincareAction` (U05, U06; large),
`SectorVacuum`, `SectorCharges`, `CentralMeasure`, `SectorFibres` (U10; large, Mathlib has no direct integral of Hilbert spaces).

**Not in the list:**
- `ProductsConverge` and `Localization` are [claimed by upstream](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8209282010). `ConstantPair`, `TorusSum`, `LimitFormBounded`, `FieldAtPoint`, `ProductsDense`, `JointSmearing` are proved in open PRs.
- `LorentzFixed` (U10): the paper proof starts from Euclidean words, the leaf from real time. That step has one paragraph only.
- `FluxAtRealTime`: closed, but without a paper proof.
- `Chessboard`: needs no new estimate, because all of them are among its premises, but it is about the torus and the lattice. The note uses cells of side 1/2, the leaf cells of side `2 m a₀`.
- `EnergyRemainder`, `AverageClosed`: no lattice estimate of their own, but they are stated for `P.limit s`, and `P.limit` is free data. To be provable alone they must first get the needed properties of the theory as premises.

## For which data does a leaf hold?

`final_of_leaves` takes data (`P`, `D`, `X`, `E`, `n`) and all leaves about **these** data. A leaf is not claimed for all data. An AI review asked for each leaf
whether it holds for every choice of the data that satisfies the stated conditions.

- **Closed statements.** `ConstantPair`, `LocalWard`, `TorusSum`, `ShellLimit`, `FluxAtRealTime`, the leaves about sectors and the leaves about one limit theory do not mention the lattice data.
- **Every admissible data:** `GridTranslation D.raw`, `SeamTranslation D.raw`, `ReflectedIntegral` (finite lattices, exact; the first two use only `Grid D`).
- **The renormalized fields have the right size.** `Renormalization` allows a factor `1 + |log a|`, which would break `FilledCells`, `PeriodicBound`, `PeriodicLimits`, `TwistedPair` and what follows from them.
  This is the content of these leaves: prove them for the fields of the notes, not for a general `P.R`, `D.R`, `X.R0`, `X.Z`.
  The same holds for the subtraction of lower fields and for completeness: `P.R` could send all fields above dimension 3 to 0, or treat the axes differently.
  Then `Derivatives`, `FieldEquations`, `FreeLimit` or `Rotations` is false.
- **The averaged scalar of the notes** satisfies the conditions on `D.z` only if the average is taken on the periodic lattice. A test function that is moved over the edge of the box must come back on the other side.
- **The lattices.** `Grid` is about the periods and about `D.a₀`. `MassComparison` ties `D.R` to `P.R` at positive mass; at mass 0 the choice `Renorm` already gives them the same coefficients. For unrelated data both leaves are false.
- **The Euclidean functions and label operations.** `E` is chosen by whoever proves the leaves; `PointFunctions`, `Rotations`, `Derivatives`, `FieldEquations` say that it is the limit of the lattice functions with the operations of the notes.
  For renormalized fields that are all 0, every leaf about the fields of A holds except `FreeLimit` and `SectorFreeLimit`: these two carry the statement that the limit is not trivial.
- **The names.** `n` and the constants of `P.limit` are chosen by whoever proves the leaves. The leaves of `Charges.lean`, `OddCurrents`, `BoxFlux`, `PhiIsPlus` and `EuclideanWard` say that the choice
  is the multiplet of the notes; `EuclideanWard` fixes the relative factor of currents and charges. Most of them are false for other names. The leaves of `Ring.lean` need no further condition once these hold.
- **The numbers of the energy.** `BoxLimits`, `LargeDeficits`, `EnergySign`, `RatioVolume` are about one `Boxes`. Alone each is false for a wrong `Boxes`. The task is to give one `B` and prove all four for it.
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
| `Grid` | `Bounds` | yes | survived | model `dyadic` (Lean, `model_grid`); on the notes' trajectory `m = 8 M₀ 3^k`, periods `3^p` | none: Only integers (q, m, H): spacings and sides are commensurable. |
| `GridTranslation` | `Bounds` | yes | the attack missed an error that upstream found: false for a scalar `D.z` that is not translation invariant. The leaf is now `GridTranslation D.raw`, without the scalar | Lean model (`model_translation`); supports stay away from the seam, so no sign and no wrapping occurs | none: No existential. |
| `ReflectionPositive` | `Bounds` | yes | survived; one odd and two odd fields tested numerically on the exact 4D integral, all four axes | Lean model (`model_reflection`); the shift by half a spacing vanishes in the cutoff limit | no: Vectors and times are given by the caller; the positivity of the actual lattice integral is the content. |
| `MassComparison` | `Bounds` | yes | survived | `m = 0` in Lean (`model_mass`); for `m > 0` one more derivative makes the test functions precompact | none: Only r. It ties D.R to P.R. |
| `FilledCells` | `Bounds` | yes | survived | holds for the model of the other bounds leaves; from Limits §3 (6) and Common (3) on paper; `|w|` and the distances are bounded at a fixed period, so one threshold in the cutoff serves all words | none: Numbers K and r, uniform in the period. The factor u is only in the proved steps FilledNumerator and VacuumLower. |
| `SeamTranslation` | `Seam` | yes | true: proved in Lean from `Grid D` alone, by upstream (#1832) and again by the reviewer; it is the only step that was missing for `Chessboard` | Lean model with nonzero fields (`Checks/SeamModel.lean`) | none: No existential. |
| `ReflectedIntegral` | `SameLimit` | yes | survived; numerical test of the full integrand for `n = 2, 3, 4`, all axes, words of 2 and 4 gluinos across the seam | true for every trajectory: change of variables in the links and in the gluino with determinant 1 | none: No existential. |
| `PointFunctions` | `FieldNodes` | yes | survived; the note assumes zero vacuum energy, now a premise (`Energy.Choice`) | nonzero two-dimensional model of `Axioms` and the reconstruction (Lean, `model_axioms`, `modelSpace`) | none: The point functions G are data of Euclid, fixed almost everywhere by the limit s.S. |
| `Translations` | `FieldNodes` | yes | survived | the functions depend on differences only; nonzero two-dimensional model of `Axioms` and the reconstruction (Lean, `model_axioms`, `modelSpace`) | none: No existential. |
| `Rotations` | `FieldNodes` | yes | survived; same premise as `PointFunctions` | `spinor_rot_poly`, `spinor_star_rot` (Lean): rotations and adjoint of spinors fit together; free theory | none: The rotations o.rot are data of Euclid, tied to s.S. |
| `Derivatives` | `FieldNodes` | yes | survived; condition on `P.R`: no note chooses it for all dimensions at once | free theory; fields normalized at a small scale (Field equations, Corollary 1) | none: The derivatives o.der are data of Euclid, tied to s.S. |
| `ReflectionPositivity` | `FieldNodes` | yes | survived; signs of odd fields checked | `form_hermitian` (Lean); nonzero two-dimensional model of `Axioms` and the reconstruction (Lean, `model_axioms`, `modelSpace`) | none: Only C; the adjoint o.star is tied to s.S. |
| `FreeLimit` | `FieldNodes` | yes | survived, again with `CanonicalSize`: logarithms and mixing with lower fields by powers of a mass are allowed (Lean, `canonicalSize_of_graded_log`) | free massless theory on a graded complement; `Label.dim n = ⊥` for `n < 6` (Lean) | no more: `CanonicalSize` fixes the scale of `T q` up to a small power. Without it the leaf followed from its conclusion. `Γ` is still not the free form. |
| `FieldEquations` | `FieldNodes` | yes | survived; excludes nothing alone, with `FreeLimit` the dimensions are equal | ranks 0, 2, 17, 50 up to dimension 4.5 agree with the free count | none: An inequality of dimensions. |
| `WordSpace` | `FieldNodes` | yes | survived | `form_hermitian` (Lean) and the space of the model | no: The Hilbert space must carry vectors of words with the inner products s.S; unique up to a unitary map. |
| `PoincareAction` | `FieldNodes` | yes | survived | standard: `bounded` gives a contraction semigroup, rotations give the cone; model | no: The representation must move the word vectors in the given way; these span the space. |
| `RealTimeFields` | `FieldNodes` | yes | survived; the added clause `field_bound` is sufficient | `OperatorBound` is uniform in the length of words; model | no: Vacuum and fields are tied to the Euclidean vectors by Quantized. |
| `CovariantCyclic` | `FieldNodes` | yes | survived, again in the weaker form (density in the norm only) | words at positive times are a core; model with two vacua | none: w is an approximation in the span of local vectors, as usual. |
| `TubeContinuation` | `FieldNodes` | yes | survived | only strictly ordered times are asked, these points are inside the tube; model | no: The function W is unique: it is fixed at Euclidean points and must have the operators as boundary values. |
| `Swap` | `FieldNodes` | yes | survived | edge of the wedge with covariance; model | none: No existential. |
| `SectorFreeLimit` | `FieldNodes` | yes | survived, again with `CanonicalSize` | one null set, since each `Label.dim n` is finite-dimensional; averages over boxes; two steps are ours, not in a note | no more: As `FreeLimit`. |
| `ManyFields` | `Chessboard` | yes | repaired 2026-12-30 (stated for the fields of the notes at mass 0; for `P.R` it was of no use, see `Chessboard`); attacked again, survived | the statement of Operators Prop. 1; free massless fields: separated supports in the box limit the number of factors | none: Numbers C, K, r for actual lattice correlation functions. |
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
| `ChargeWitness` | `Charges` | yes | survived | signs agree with the constant -1 in `Reflection` | no: The cutoff g must equal the given profile inside the ball and give the exact commutator with every field. |
| `SpinTable` | `Ring` | yes | survived | count of labels 6, 24, 85 by spin; one type (0,1) is left after the field equations | no: Labels must have given spin and dimension and span the actual space. |
| `SquareNotClosed` | `Ring` | yes | survived | the only highest left scalar of dimension 4 is the square of the plus field; false only without the anomaly, which is assumed | none: No existential over data. |
| `InfinitesimalExact` | `Ring` | yes | survived | boundary cases of dimension 3 and 3.5 checked by weights | no: W must be a primitive of the infinitesimal rotation. Doubt: elementary to pass to RotationTrivial, so little smaller. |
| `EuclideanExpansion` | `Ring` | yes | survived | free composite fields; separated words reduce to time order by rotations and exchange | no: One coefficient D for all words, with an error of a power of the distance, for functions fixed by the theory. |
| `EnergyRemainder` | `Ring` | yes | survived | the spaces of labels are finite dimensional, so finitely many words fix the coefficients | none: Numbers weight, δ, r, C; the expansion is given. |
| `NeutralExact` | `Ring` | yes | survived; same content as `Xi.ChargeFour` | the charge acts by powers of `i`; weights of `Q̄_-` agree | no: The charge ch must act on φ and the variations with prescribed signs. |
| `NeutralExpansion` | `Ring` | yes | survived | average of an expansion over the charge of order four | no: Must be an expansion of the theory; c is the two-point function and A is fixed modulo nonscalar labels. |
| `AverageClosed` | `Ring` | yes | survived | average over rotations; uses `Q̄ φ = 0` | none: Numbers δ, r, C. |
| `JointSmearing` | `SectorNodes` | yes | survived; stronger than the usual kernel theorem because the values are vectors | `two_jointSmearing` (Lean, all `k`); Schwartz space is nuclear, or expand in Hermite functions | no: Φ must agree with products of fields on product tests; unique by density. |
| `ProductsDense` | `SectorNodes` | yes | survived | `k = 0` proved in Lean; `k ≥ 1` by Hermite functions and a cutoff | none: No existential over data. |
| `TubeFunction` | `SectorNodes` | yes | survived | `k = 0` proved in Lean; the time gaps of `f` give one kernel for all theories | no: One function for all theories; its boundary values fix it. |
| `Localization` | `SectorNodes` | yes | survived | `two_localization` (Lean) | no: The operator must agree with the fields and have the stated bound. |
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
| `SeparatedWords` | `XiSymmetry` | yes | survived | free fields; separated words are obtained from ordered ones by rotations and exchange | none: No existential over data. |
| `EuclideanWard` | `XiSymmetry` | yes | survived; the review had also the clause that total variations vanish, which is now proved (`total_of_chargeAction`); needs zero vacuum energy | on paper: three free vector multiplets, where the current is nonzero and its flux around a field is one unit; a cutoff function exists for every separated word (Lean) | none: No existential over data. |
| `TwistedPair` | `Xi` | yes | survived, again in the weaker form without the upper bound (zero modes, signs and a vanishing vacuum checked); needs the side, the profiles and the scalar of the notes, see above | four zero modes give a nonzero positive pair; signs of the plus bilinear square to +1 | no more: The free scalar was removed. The leaf is: vacuum positive, pair at least `c` times the vacuum. |
| `PhiIsPlus` | `Xi` | yes | survived; a condition on the names of `P.limit` | `φ` and its mirror are independent, so the names can be chosen | none: One number z; a condition on the names, as the docstring says. |
| `MassZero` | `Xi` | yes | survived; a later round found a wrong case: `X.R0` was free data at positive mass, now tied by `Renorm.atZero` | a theorem for a massless trajectory (Lean); the mass vanishes faster than every power of the spacing | none: No existential over data. |
| `PeriodicBound` | `Xi` | yes | survived twice; the cutoff may depend on the tests, which is weaker than the note and enough for our proof | nonempty premise (Lean); note Main gap §3 | none: Numbers C and seminorms. The lower bound of the vacuum relative to the numerators is part of the leaf. |
| `PeriodicLimits` | `Xi` | yes | survived twice; it does not follow from `PeriodicBound`: that says nothing about the words of A, and its cutoff depends on the tests | countable dense set of tests and a diagonal sequence | no: Only subsequences may be chosen, and along them all correlation functions must converge. |
| `PeriodicLocal` | `Xi` | yes | survived twice | the shift is periodic on all four axes; the twist acts trivially on gauge invariant fields | none: No existential. |
| `NullInP` | `Xi` | yes | survived twice; true only because the mean value of A is subtracted | a field that is 0 in A is a multiple of the field equations | none: No existential. |
| `SameExpansion` | `Xi` | yes | survived | a mean value that differs between A and P is absorbed by the nonzero one-point values | no: The same coefficients must serve the two functionals ω and ν. It is a clause of the parent, taken verbatim. |
| `PlusCarried` | `Xi` | yes | survived, again in the weaker form (closeness only); a later round found a wrong case: `X.R0` was free data at positive mass, now tied by `Renorm.atZero` | contact term cancels on the zero modes; shifts by null labels vanish by `NullInP` | none: No existential. |
| `BoxLimits` | `Energy` | yes | survived; the end points of the interval are not fixed by the almost-everywhere clause, harmless because `slope` closes it | four coupling leaves hold together in a nonzero Lean model (`abstract_family_sat`); on the lattice both partition functions are analytic in the coupling and positive | YES: Clause vacuum only: w = log of the vacuum integral, H = 0. The other clauses fix e and u as lattice limits. |
| `LargeDeficits` | `Energy` | yes | survived | `abstract_family_sat` (Lean); the fixed first volume goes into the constants | YES: Clauses meas and rare hold with H = 0; then growth says that e is bounded, which is stronger than the note. |
| `EnergySign` | `Energy` | yes | survived; the null set may depend on the bound and on the period, countably many are enough | `abstract_family_sat` (Lean); note Lemma 7 and Theorem 2 | none: No existential; its strength depends on the free H of Boxes. |
| `RatioVolume` | `Energy` | yes | survived; it is the corollary of the note, the one-step recursion is inside its proof | `abstract_family_sat` (Lean); continuous functions on a compact interval | none: No existential; u is fixed by BoxLimits.ratio. |
| `BoxFlux` | `Energy` | yes | survived two attacks; sign, order of indices, seam and contact terms checked | a programme with nonzero vacuum integral satisfies it with the other energy leaves (Lean, `programme_energy_sat`) | YES: With Choice P.tr the energy tends to 0 and κ is bounded, so κ = 0 works: the leaf is zero lattice flux. |
| `OddCurrents` | `Energy` | yes | survived; cannot be derived from the other leaves (Lean: `built_and_oddConserved_independence`) | an identity of labels in the limit, true in a mixture and without zero energy | none: No existential. |
| `FluxAtRealTime` | `Energy` | yes | survived; sign and factor checked for the free Weyl fermion | the review gives a paper argument that needs no Lorentz covariance of the currents: the jump of the smeared function has derivative 0, so it is constant; offered to upstream | none: No existential. |

## Wanted for `FixedPeriodBound` and `LimitBound`

All names are in `LatticeDag.BoundsSplit` (`LatticeDag/Bounds.lean`). OA = `n1/research/overlap_adjoint_20261205`. "Conditional" = the note assumes the
estimates of the November manuscript (PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`). `W0` = `wordVal D.R D.z`: expectation of an ordered product of
smeared fields minus the scalar of the notes, gluino mass 0. No leaf has a Lean proof upstream.

| Lean name | wanted, in one sentence | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `Grid` (B1) | On the chosen trajectory the first spacing `a₀` is a multiple of every `a N`, and the periods are `2H` cells of side `2 m a₀` with `m` as large as we want. | OA `overlap_schedule_common_dec26.md` (1), (4), blob `c07cdcd69795530093b3566ba10ce8640ca61923`; OA `overlap_schedule_limits_dec26.md` §3, blob `6cb1cb6755310124994ad9b99596bf95b2c66336`; same trajectory for the other nodes: OA `overlap_gap_application_dec27.md` §1, blob `73c0755ff6ccb44c5aed0196ce2dcff814558b8f` | none | one trajectory of our type with the selected periods; elementary | nobody |
| `GridTranslation D.raw` (B3) | The expectation of a word of fields **without subtraction** does not change under a translation by a vector of `a₀ ℤ⁴`, exactly, if no support crosses the seam. The scalar is a separate condition, `ScalarTranslation D` in the choice `Renorm`; `gridTranslation_of_raw` joins them (`Shift.lean`). | OA `overlap_schedule_translations_dec26.md` (3), blob `5f988c639db34254db83b538ce41e709b3d2a66e` | none found | invariance of the Haar measure, the action and the Berezin integral of U01 under a lattice shift, with the spin sign at the seam; true for every `D` with `Grid D` | **upstream**: proved in Lean in [#1832](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1832), not merged; its `verify.py --objects` passed here |
| `SeamTranslation D.raw` (B3') | As B3, but each field may also go back into the box by its own number of periods, with one sign for each odd field and each passage through the seam. `Chessboard` needs it for the reflections in all cell walls. It contains B3 (`gridTranslation_of_seam`); `seamTranslation_of_raw` adds the scalar (`Seam.lean`). | OA `overlap_schedule_translations_dec26.md` (3) for the shift; the notes use the cyclic form without a proof (Operators, Lemma 1 (17)) | none found | the same change of variables as for B3, with the sign of the gluino; true for every `D` with `Grid D` | **upstream**: proved in Lean in [#1832](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1832), not merged; its `verify.py --objects` passed here |
| `ReflectionPositive` (B4) | For words in the positive half of any axis the matrix of `W0 (Θ F_i · F_j)` is positive up to an error that vanishes with the cutoff. | OA `overlap_schedule_reflection_dec26.md` §1 Claim (1), §5 (13), (14), blob `beb174559c379ad9e4ffc9b8e89671e49aeee1ba`; conditional | none for the overlap action | the step from the plane `(k+1/2) a₀` of the note to the coordinate plane 0 (lattice shift with the averaged scalar, then a shift by `a/2`) is not written | nobody |
| `FilledCells` (B6) | The expectation of a word with at most `k` fields in each cell of the torus is at most `K^(number of cells)`, `K` independent of period and cutoff. Two steps with one scalar `u`: `VacuumLower u` (`\|Z\| ≥ exp(u - C side⁴)`) and `FilledNumerator D u` (the undivided integral is at most `e^u K^(number of cells)`); `filledCells` puts them together. **Not split further:** #1766 (merged, `ef87d570d`) proves in Lean the steps after the renormalization group estimates (recursion, sums, extraction) and ends in this statement (`XuGap.Filled.cell_bound`). Its hypothesis "there is a representation" is equivalent to `FilledNumerator`, by a trivial choice of the expansion, so it is not a smaller leaf. **Missing:** (i) the actual expansion, with entries, sheets and terms fixed by definitions (on paper: `post100_actual_physical_source33_20261230/B7`); (ii) its identity with the numerator; (iii) **the field dictionary**, a separate obligation about the chosen `D.R`: the single field of the notes is `D.R.smear` minus the scalar `D.z`; (iv) the estimates `Sources` and `Account` of #1766. Cell walls: the unshifted cells of that note are ours. | OA `overlap_schedule_operators_dec26.md` Prop. 1 (11), blob `5fdc4007b02847b5bae766d53876d553a19fee4e` (shortest: density at level 0, no observation); or OA `overlap_schedule_limits_dec26.md` §3 (2)-(7), §2 (1); conditional; first step: OA `overlap_schedule_common_dec26.md` §1 (3), conditional | Lean `XuGap.Filled.cell_bound` (#1766), conditional on `CellSources` and `VacuumLower`; scalar recursion: Lean `OriginalMixedScaleVolume944`, `OriginalMixedScaleBootstrap944`; #1721 `B1` (empty word only, paper); #1724 rough packing; #1726 rare flags; #1731 `NP/U1-actual-canonical-fixed-resolution-…` (paper: period-uniform bound at one fixed resolution, canonical fields only) | the estimates of U03 and U04 for the actual integral. From them the notes prove the bound with fields in every cell, constant uniform in the period, already divided by `Z` (audit in #1757, on paper). For the first step #1721 `B1` takes the Common lower bound as an input, so it is no independent proof | upstream (Dot), claimed on #1686, 2026-12-29 23:49 UTC; needs `VacuumLower` with the same `u` |
| `MassComparison` (B7) | At a fixed period the words with mass `m = a ρ` and their own subtractions have the same cutoff limit as the massless words, uniformly on bounded test functions. The scalar of `P.R` is `tiedScalar`: each single field has the mean value that it has in the notes (`scalar_unique`: there is no other choice, up to an error that tends to 0). | #1628 `mass_gap_d01_common_residual_trajectory_20261229/products.md` §4 (4), blob `66517c580bb313e7e39b2dd7e772f139223d7f7b`; `limits.md` §1, blob `5d190d946f525ee1dacea313d1352155faa1e392`; conditional | that packet (paper) | (4) is for retained vectors at a fixed stop; `limits.md` §1 goes to the microscopic words. No Lean. Not needed if the trajectory has mass 0 | D01 |

**#1787 against `FilledCells`** (draft, head `c649356c5`, `mass_gap_u04_actual_ward_gram_20261230`; upstream U04 owns it; read, not compiled by us). It proves in Lean
an exact square of the undivided integral of ordered gluino rows as a determinant, also when the vacuum of a link field is 0. From **one open input**, the trace
estimate `PowerProfile` (or `SlotSource`) with constants uniform in cutoff and period, `many_rows` bounds every ordered word of at most `k₀` rows per cell, each of
physical length at most `L`, by a constant to the power of the number of cells, divided by the vacuum.
- *What would follow from the trace estimate:* the vacuum integral is positive on each lattice; and the bound of `FilledCells` for words of **linear** gluino rows.
  Take `u = log` of the vacuum: then `VacuumLower u` is trivial and the bound is `FilledNumerator` for such words.
- *No label of ours is such a word.* One gluino is not gauge invariant, so each label in `D.G` has at least two gluinos, or clovers, or both. No instance of `FilledNumerator`
  follows directly, except the empty word, which is trivial for this `u`.
- *What stays of `FilledNumerator`:* (i) two or more gluinos at one site. As a sum of products of rows at single sites, a bilinear has a total charge of order
  `a⁻⁴`, so the cancellations of the renormalization are needed. (ii) Clovers: their size `a⁻²` is not bounded on all link fields, so one needs their moments
  in the positive weight of #1787. (iii) The field dictionary for `D.R` and `D.z`. (iv) The contact terms, see below.
- *What stays of `VacuumLower`* for the scalar `u` of the notes: the trace estimate compares the vacuum with the positive integral `Z_a`; a lower bound
  `Z_a ≥ exp(u - C cells)` is a separate statement. It is easier in one point: the integrand of `Z_a` is positive and has no zero modes.

The estimates behind B4 to B7, one by one: `INPUTS.md`. B5 is no longer a leaf: for a free `u` it is empty (`Model.vacuumLower_free`), and the two steps for some `u` say the same as `FilledCells` (`Model.filled_iff`).

Not wanted for these two bounds: upstream's U09, and any estimate of the difference of two flag histories.

## Leaves of the one renormalization `P.R`

Lean: `LatticeDag/SameLimit.lean`, `LatticeDag/Prescriptions.lean`, namespace `LatticeDag.OneMap`. Notes are in `n1/research/overlap_adjoint_20261205/`.
Proved: from `Prescriptions` and `ReflectedIntegral` there is one map `P.R` that commutes exactly with the four lattice reflections and with fermion
parity, has all fields of the prescriptions modulo fields that are 0 in the limit, and sends the label of `φ` to the plus bilinear (`exists_one`).

| leaf | what to show | paper proof | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `ReflectedIntegral` | On each finite lattice the reflected word in the opposite order has the complex conjugate correlation function, for the overlap operator with the antiperiodic seam | `overlap_schedule_reflection_dec26.md` §5 before (13); `overlap_antiperiodic_hierarchy_dec25.md` §4 | none | a finite change of variables in the links (Haar measure) and in the gluino (Berezin integral); no estimate | **upstream**: proved in Lean in [#1832](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1832), not merged; its `verify.py --objects` passed here |

**`Prescriptions` is not a leaf.** It lists the properties that the fields of the notes have (one map for each highest dimension, exact symmetry only modulo
fields that are 0 in the limit). Its data are free, so "some data have these properties" is equivalent to the conclusion of `exists_one`
(`Checks/Trivial.lean`, `prescriptions_iff`). **Missing first is a definition:** the prescriptions of the notes as polynomials `Raw` in Lean. Then the
properties are a leaf: `overlap_fields_all_dimensions_dec25.md` Theorem 4 (b); `overlap_schedule_older_fields_dec26.md` Theorem 2 (b), (c), (9), only up to dimension 9/2;
`overlap_schedule_reflection_dec26.md` §5 (13), (14), conditional on the RG estimates. Owner: nobody. `ReflectedIntegral` is used for `exists_one` only.

### `ContactIsLower`: contact terms from dimension 7 on

**The gap.** The notes order each field by itself: they remove the contractions between two gluinos of one field. For dimension
at most 5 this changes a field of type `Raw` by a number only, which the subtraction of the mean value removes. For dimension 7 it does not
(`post100_actual_physical_source34_20261230/NP`, the note on low weights and the one on the alternating link field): there is a link field on which
every clover vanishes, but the contraction is not constant. So the ordered field of the notes is not a polynomial `Raw` plus a number, as a function of the link field.
- *Does this contradict a leaf?* No. The leaves ask for a map `P.R` with values in `Raw` whose correlation functions have a limit. The example compares two
  functions before the integration, and the authors say so. Two fields may differ there and have equal limits; `null` in `SameLimit.lean` is this relation.
- *What it takes away:* the notes prove the estimates for the ordered fields. For labels of dimension 7 and more they are therefore no proof for a field
  of type `Raw`. This concerns every leaf about all labels at once, first `FilledCells` and `Prescriptions`; not the plus bilinear (dimension 3).
- *Leaves touched* (they speak about all labels, so also about dimension 7 and more): `FilledCells`, `ReflectionPositive`, `MassComparison`; `PointFunctions`,
  `Translations`, `Rotations`, `Derivatives`, `ReflectionPositivity`, `ManyFields`, `FreeLimit`, `SectorFreeLimit`, `FieldEquations`; `SeparatedWords`, `EuclideanWard`,
  `MassZero`, `PeriodicBound`, `PeriodicLimits`, `PeriodicLocal`, `NullInP`, `SameExpansion`, `PlusCarried`; and the step `Prescriptions`. Not touched: exact statements on one
  lattice (`GridTranslation`, `ReflectedIntegral`), the leaves about the multiplet (dimension at most 4), and the leaves about a limit theory.
- *Smallest statement that would close it,* **`ContactIsLower`** (no paper proof found; not in Lean, because the ordered fields are not defined there). Let `P` be a gauge
  invariant polynomial `Raw` of dimension `n/2` and `:P:` the same polynomial without contractions inside. There are finitely many `Raw` polynomials `Q_j` of lower
  dimension and numbers `b_j`, `b_0`, which depend on the cutoff but **not on the link field**, with `|b_j|` at most the power of `1/a` given by the dimensions (up to
  logarithms), so that the rest `ρ = P - :P: - Σ b_j :Q_j: - b_0` is negligible: if one field of a filled word is replaced by the smeared `ρ`, the undivided integral is at
  most `η e^u K^(number of cells)`, where `η → 0` with the cutoff at a fixed period.
  Then the estimates pass from ordered to ordinary fields by a change of the lower subtractions in `P.R`, by induction on the dimension.
- *First case to try:* two gluinos and four differences (dimension 7). There the contraction is an average of traces of closed loops of four links.
- *The other way out:* `smear` reads the ordered field. That changes the definition in `LatticeGap/Limit.lean` (#1713) and needs a review of the final statement.
- Separately, `overlap_fields_all_dimensions_dec25.md` §1 says that the estimates on marked arrays are used for order 5 and are not yet read for higher order.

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
| `ManyFields` | k separated fields of the notes, at mass 0, are bounded by one factor for each field and one for the volume, in norms without weight. Stronger than `FilledCells` in the power of the distance | Operators Prop. 1 (11) | none | all | nobody |
| `Chessboard` | `ManyFields`, with reflection positivity on the torus and the grid, all at mass 0, gives the bound of one field between two states; `MassComparison` carries it to `P.R`. The cyclic translations of cells are the leaf `SeamTranslation`. All premises are in the statement, so it can be proved for every programme; no renormalization group | Operators Lemma 1 (17), Prop. 2 (18), Thm 1 (1); Limits §4 | `OriginalU05OSContractionScalar851`; `Chess.one_cell` here has the step for one cell | the step for one abstract contraction only | nobody |
| `FreeLimit` | at short distance fields, rescaled by their canonical dimension up to a small power, have independent two-point functions, as in the free theory | Short distance Thm 1 (9); Field equations Lemma 1 | none | all; same condition on `P.R` as `Derivatives` | nobody |
| `FieldEquations` | up to each dimension there are at least as many null fields as in the free theory | Field equations Thm 1 | none | all | nobody |

### Closed: from Euclidean functions to operators (no lattice)

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `WordSpace` | the Hilbert space of words at positive times | Operators §1; Generation §1 | `originalU05OSCompletion851` (3341582b6) | the form on words of fields as input; short | upstream U05 |
| `PoincareAction` | the Poincaré group acts, invariant vacuum, spectrum in the forward cone | Generation Cor. 2; Forward cone Thm 2; Symmetry Thm 4 (b) | `originalU05ConeBandsAssemble851` (ae5e567dc), `originalRNMultiplierRep851` | cone bands and multiplier are hypotheses; no Euclidean rotations | upstream U05, U06 |
| `RealTimeFields` | fields as operators at real time with energy bounds; null labels give zero | Operators Thms 1, 2, (1)-(5) | `originalU06ActualSmear_adjoint851` (59425a255) | one bounded observable only | nobody |
| `CovariantCyclic` | the Lorentz group moves the fields; local vectors are dense in the norm (all powers of the energy follow, #1762) | Operators Thm 3 (a) (6), (c) | `originalRNMultiplierRep851` | no fields there | nobody |
| `TubeContinuation` | vacuum expectation values continue to the tube, with values `G` at Euclidean points | Operators §6 (26), Thm 3 (c) | `LatticeGap.continues_unique` (ours) | existence | nobody |
| `Swap` | two neighbours at spacelike distance can be exchanged in vacuum expectation values | Operators Thm 3 (b), set (27) | `actualRNGraphLaw_local` (66d5dbeea) | it assumes that the bounded operators commute | nobody |

### About the sectors

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `SectorFreeLimit` | the same in almost every sector | Sectors §6, proof of Thm 5, (14); two steps are ours, see the docstring | `mass_gap_h1_native_point_transfer_20261228/SelectedSectors.lean` | no statement there that fields are not zero | upstream, `SelectedSector` (Issue 305, comment 8200807858); do not start without them |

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
| `ChargeWitness` | one localized current per region whose commutator with every field is the varied field | Operators Thm 4 (b), (9) with (8); `overlap_norm_charges_dec26.md` (1e98715c10) (1) | `LocalStress.stress_from_one` (#1725) uses it | nothing produces it | nobody; user of it: #1725 |

Not leaves any more: `CurrentConserved` and both traces, by `TraceBalance.derive` and `TraceBalance.conserved` of #1743 (merged), application `conserved_of_leaves`; `MixtureInjective`, by `FieldNodes.mixtureInjective_of_leaves`.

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
| `EuclideanExpansion` | Two fields at short Euclidean distance are a number plus one field beside all separated words, with covariant, continuous, power-bounded coefficients. | Expansion, Theorem 1 (2), (26), Proposition 3; Energy (20) | `CommonRing.ShortExpansion`, `WindowExpansion` | expansion at points from the actual theory; covariance | nobody |
| `EnergyRemainder` | Such an expansion holds on the time-zero plane between powers of `1+H`. | Energy, Theorem 2 (4)-(6); uniqueness in Expansion, Theorem 1 | none | all | nobody |
| `NeutralExact` | There is a charge modulo four, and a closed neutral scalar of dimension at most 6 is `Q̄_-` of a left scalar of right weight one half. | Charge §4; Ring, Theorem 1 (b), §5, and Theorem 2 | `CommonRing.NeutralShell.exactness` | ranks and coefficients are assumptions there | nobody; same content as `Xi.ChargeFour`, prove once |
| `NeutralExpansion` | The pair `φφ` has an expansion whose number is the two-point function and whose invariant part is neutral, of dimension at most 6, with a power bound. | Ring §6 "The expansion"; Expansion, Theorem 1 at order 6; Energy (5), (20); Charge §4 | none | after the three leaves of `Expansion`: order 6, centered number, average over the charge | nobody |
| `AverageClosed` | The invariant part of the `φφ` coefficient has a `Q̄_-` variation that is small like a power of the distance. | Ring §6 "Variation"; Symmetry (3) | `GoT.Proof.ExpansionCompatible` | assumes `SYM T`; average over rotations | nobody |

Not leaves: `PairConstant` is proved (`PairConstant.lean`). `Ring.LabelAlgebra` follows from `ChargeScale`, `Charges.LabelAlgebra`, `ChargeSpin` (`labelRules`). `MixtureInjective` (used for `AverageClosed`) follows from the field
leaves (`FieldNodes.mixtureInjective_of_leaves`).

## Wanted: 12 lemmas for `Disintegration`, `SectorExpansion`, `SectorContinuation`

Lean: `n1/research/lattice_gap_dag_20261229/LatticeDag/SectorNodes.lean`, namespace `LatticeDag.Sectors`.
SECTORS = `lattice_gap_statement_20261229/SECTORS.md`, blob 01a31e373. OA = `overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md`, blob 6796a9758.
R3 = `.local/lat/review/gemini3/REPORT.md`, section A2: a paper proof of `Disintegration` for any `Theory`. It was written by an AI and read once;
it is not a published source.
"Mixture": a theory with many vacua. "Sector": one of its parts, with one vacuum.

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `LorentzFixed` | A vector fixed by the translations is fixed by the Lorentz group. | OA Theorem 1, §2; from real time to Euclidean words: R3 step 2 only | `actualCommonLorentz_extension` | it assumes this (`hFix`); the OA proof starts from Euclidean words, we have a real-time `Theory`. The reviewer gives the step in outline: continue to Euclidean points, rotate by 2π | U10 |
| `CentralMeasure` | The projections of the commutant form a measure on a standard space, and `Ω` generates all vacua under them. | OA Theorem 2 (a), (b); §4 (12); R3 steps 1, 3, 4 | `actualCommonGraph_exactAbelian`, `actualCommonCenterPVM_exists` | both are for upstream's selected graph; needed for each `Theory` | U10 |
| `SectorFibres` | For almost every point a sector with fields, energy bounds and covariance, with the right mean values. Not asked: the cone, the Lorentz invariance of the vacuum, density in the energy norms. | OA Theorem 3 (4), (a); R3 steps 4 to 6 | `mass_gap_u10_actual_RN_selected_typed_sector_dec29` | the relations of the sector are its inputs | U10 |
| `SectorCharges` | Almost every sector has the supercharges. That they annihilate the vacuum is not asked. | OA Theorem 3 (b); R3 step 6 | `mass_gap_supercharge_domains_and_uniform_sectors_20261229` | done there for noninteracting shells only | U10 |
| `SectorVacuum` | Almost every sector has one vacuum. The Lorentz invariance of the vacuum is not a premise; it is proved from this leaf. | OA Theorem 3 (c), §4 (12); R3 steps 4, 6 | `mass_gap_u10_actual_RN_groundcut_primitive_20261229` | the vacuum projection of the fibre is an input | U10, U18 |
| `Localization` | The scalar product over a set of sectors comes from one operator that commutes with energy and fields. | SECTORS Lemma 2 | `actualCommonGraph_exactAbelian` | it does not start from a given decomposition | **upstream** ([claimed](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8209282010)) |
| `ProductsConverge` | The product of two fields has a limit at two different points of one time, as a form, continuous in the points. | SECTORS Lemma 4 (a) | `GoT.Proof.PointField` | products; use of locality | **upstream** ([claimed](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8209282010)) |
| `FieldAtPoint` | One field at a point is a form on smooth vectors. | SECTORS Lemma 4 (b) | `GoT.Proof.PointField` | it is stated for `SYM T`; only bound, spectrum and translations are used | **upstream**: proved in Lean in [#1861](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1861), not merged |
| `LimitFormBounded` | A limit of energy-bounded forms is energy-bounded. | SECTORS §3.3, step 1 | `banach_steinhaus` (Mathlib) | the Fréchet space of smooth vectors; from continuity in each variable to joint continuity (Baire) | **upstream**: proved in Lean in [#1857](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1857), not merged; its `verify.py --objects` passed here |
| `JointSmearing` | A product of smeared fields on `Ω` is one continuous map of a test function of all points. | **no paper proof in the notes**; upstream wrote a [proof plan](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8207695077) (kernel theorem, quoted in SECTORS §4.1) | `Fields.field_bound` | the kernel theorem for Schwartz functions | **upstream**: proved in Lean in [#1833](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1833), not merged; its `verify.py --objects` passed here |
| `ProductsDense` | Products of compactly supported test functions are total in the Schwartz functions of `k` points. | **no paper proof in the notes**; upstream wrote a [proof plan](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8207695077) (quoted in SECTORS §4.1) | none | all of it | **upstream**: proved in Lean in [#1833](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1833), not merged; its `verify.py --objects` passed here |
| `TubeFunction` | The vacuum function in the tube, and its Euclidean integral as the distribution at a test function `Ψ f` that is the same for all theories. | SECTORS §4.1, Lemma 5 | `GoT.Lib.Lorentz` | the function in the tube | nobody |

For the author of `SelectedSector` (U18): `LatticeGap.ValueSquared` is proved in `LatticeGap/ValueSquared.lean` and may replace the scalar square step.

## Leaves of PairSaturation, PlusField, PeriodicFunctional, AuxiliaryTransfer, EuclideanSymmetry

Lean: `lattice_gap_dag_20261229/LatticeDag/`, files `Xi.lean`, `XiTransfer.lean`, `XiSymmetry.lean`, namespace `LatticeDag.Xi`.
A is the large antiperiodic torus with the mass and the renormalization `P.R`. P is the small fixed torus of side `X.d` with 't Hooft
flux, mass 0 and the renormalization `X.R0`. `X.Z` is the scalar in front of the bare plus bilinear.
`OA` is `n1/research/overlap_adjoint_20261205`, `MG` is `n1/research/mass_gap_20261227`. Notes: MG Twisted pair (`gap_twisted_pair_dec27.md`,
blob 0f4334c0), MG Periodic functional (`gap_periodic_functional_dec27.md`, blob 5b97cfa5), MG Nonvanishing.
`TwoPointIsXi` is proved (`Pair.twoPointIsXi` in `XiPair.lean`) and has no leaf. `PlusRenormalized` is proved from the choice of `P.R` and `X.Z` (`Renorm.plus`).

### About the lattices (`Xi.lean`, `XiSymmetry.lean`)

| Lean name | Task | Paper source | Closest merged theorem | What is missing | Who |
|---|---|---|---|---|---|
| `TwistedPair` | Show that the vacuum integral of P has positive real part and that the integral of the pair of plus bilinears is at least `c > 0` times it, `c` independent of period and cutoff. No upper bound is needed | MG Twisted pair (4); conditional on the November estimates | `physical_response` (#1700): positive vacuum and a positive floor of the pair for fixed physical tests; `held_ratio` (25f786f01) | one constant for all periods and cutoffs (the floor of #1700 may tend to 0); the identification of their P, tests and scalar with ours; `held_ratio` assumes its inputs | upstream U14, U15: #1700, #1687, #1491 |
| `PhiIsPlus` | Show that `φ` of the multiplet is the field of the plus bilinear, up to a factor | OA Supercharge algebra (13)-(16) | none | all | nobody |
| `MassZero` | Show that the limits of A at the residual mass with `P.R` are those at mass 0 with `X.R0`, for words and for the plus bilinear | #1628 `products.md` §4 (4), `limits.md` §1; conditional | none; `massZero_of_massless` proves the massless case | Lean; the clause for the plus bilinear is not written | D01 |
| `PeriodicBound` | Bound the separated correlation functions of P with finitely many derivatives of the tests | MG Periodic functional §3 with (1), (4), (5) | `actual_ordered_centered_quotient` (3b47cb135) | it takes the bound as a hypothesis | upstream U16 |
| `PeriodicLimits` | Choose cutoffs and periods along which all separated words of A and of P converge | MG Periodic functional §1 assertion 1, §3 | `bounded_complex_tests` (2b7858abb), applied in `Map/PeriodicExtraction.lean` | from countably many words to all; for P from `PeriodicBound`, `Periodic.corr_label`, `Periodic.corr_test` | upstream U16 |
| `PeriodicLocal` | Show for the limit of P: derivative of a field, translations, moving a test by a period | MG Periodic functional §1, §3; OA Field equations Corollary 1 | `PeriodicRows.descend` | it assumes the rows; the approximation of translations by lattice steps | upstream U16 |
| `NullInP` | Show that a label with zero limit in A has zero limit in P | MG Periodic functional §1 assertion 2, §4 (7); assumed in `periodic.md` (`b5088c37`, #1767) | `PeriodicRows.descend`, `actual_ordered_centered_quotient` | field equations with small remainders are assumed | upstream U16 |
| `SameExpansion` | Show that A and P have the same expansion of a pair at short distance, with the same field and number | MG Periodic functional §1 assertion 3, §5 (9)-(11) | none for (9) | all | upstream U16 |
| `PlusCarried` | Show that a field equal to `Z` times the plus bilinear in A equals it in P, in the pair | MG Periodic functional §4 (7), (8); OA Older fields (9), Theorem 2 | `actual_ordered_centered_quotient` | as in `NullInP` | upstream U16 |
| `SeparatedWords` | Show that words of A with disjoint supports converge to the integrals of the point functions, also if not ordered in time | OA Schedule operators Lemma 2 (b) (24), (25); OA Schedule limits §1 | `actualNativeRow_locality` | the limit | nobody |
| `EuclideanWard` | Show in A that the flux of a supercurrent around a field is its variation. (That the total variation of a word is zero is proved: `total_of_chargeAction`.) | OA Schedule symmetry Lemma 1 (a), Theorem 1 | `originalU11RawFluxFromActual851` | the limit of the raw fluxes | upstream #1665, #1718, parts at a cutoff |

Satisfiable because:

- `TwistedPair`: the note proves more, with an upper bound, for the intended `Z`. `c` comes before the period and the cutoff. The four plus zero modes give a pair of positive sign, and the vacuum is positive. The tests `X.f`, `X.g` are fixed.
- `PhiIsPlus`: there is one label `V` with this class, and in the notes `φ` is defined as its field, so the factor is one.
- `MassZero`: for a massless trajectory proved in Lean. With a residual mass: smaller than every power of the cutoff logarithm at each fixed period. The second clause has the premise `PlusInA`, which excludes an arbitrary `Z`.
- `PeriodicBound`: the words are divided by the vacuum, so its lower bound relative to the numerators is a part of this leaf. The constants depend on the labels and on the compact sets, not on the period or the tests. The premise makes the supports disjoint on the torus, also across a period. No test in contact.
- `PeriodicLimits`: compactness, for a countable dense set of tests and a countable spanning set of labels, with a diagonal choice. It is a statement "there are `q`, `e`". The pair of plus bilinears need not converge; `PlusCarried` says that it is close to the pair of the field.
- `PeriodicLocal`: `v` in `period` is a multiple of `d`, a symmetry of P for gauge-invariant fields (the spin structure of P is periodic). `translate` moves all tests together. All tests stay disjoint in the cube.
- `NullInP`: the zero label satisfies it. For others the field equation holds in A and P with the same coefficients and remainders that go to zero. It includes the one-point function: the mean of a null field is the same in A and P in the limit.
- `SameExpansion`: a free field satisfies it with `D = 0` or a Wick product. `r` is the sequence of spacings; `D` is chosen after the profiles and before the words, as in the node. `ω`, `ν` are determined by the premises on the words that occur, since `read` is onto.
- `PlusCarried`: the note proves it for the intended field; the counterterms of the bilinear are the same in A and P because both use `X.Z` and `X.R0`. The mean of A at mass 0 is subtracted in both terms.
- `SeparatedWords`: a Gaussian field has these kernels. Only disjoint supports. See the doubt about equal times in `REPORT.md`.
- `EuclideanWard`: the free supersymmetric multiplet satisfies it. `F = 1` near `g` and its support avoids the other tests, so no other contact term enters. Zero energy removes the constant contact of `J̄` around `J`.

### About an arbitrary theory (`XiTransfer.lean`)

They do not mention the lattice. All follow MG Nonvanishing; nobody owns them.

| Lean name | Task | Paper source | Closest merged theorem | What is missing | Who |
|---|---|---|---|---|---|
| `ConstantPair` | A bilinear functional of tests that is bounded and vanishes on derivatives is a constant times the two integrals | standard; used in §2 (6) | none | Mathlib has no such lemma for distributions | **upstream**: proved in Lean in [#1849](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1849), not merged; its `verify.py --objects` passed here |
| `LocalWard` | The Ward identity of `Q̄_-` near one field holds in P, from the common expansion | §1 (2)-(4) | `actual_rotated_scalar_equal` (958d1cada) | the identity in the limit | nobody |
| `TorusSum` | A conserved odd current with local Ward identity has zero total variation on the torus | §1 (5) | `SeparatedVariation.periodic` (871fd006d) | partition of unity on the torus | **upstream**: proved in Lean in [#1852](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1852), not merged |
| `ShellLimit` | With radial profiles the coefficient of `φφ` becomes invariant under rotations and the charge modulo four, and closed under `Q̄_-` | §3 (8), (9) | `PeriodicRows.periodic_from_null` | the limit argument | nobody |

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

### About the partition functions, on one interval of couplings

The upstream theorems in this table (names with 851) are about abstract functions of the coupling. None mentions the lattice.

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `BoxLimits` | at a fixed period and almost every coupling, `Z_A` (normalized), `Z_P/Z_A` and `e` have limits, the first two positive | Vacuum energy Lemmas 2, 3, 5, Prop. 1 (13), (14) | `originalU05RatioTraceLog851`, `originalU05RatioShiftLimit851` | derivative and convergence are hypotheses there; the local estimates for the twisted ensemble | nobody |
| `LargeDeficits` | large deficits are rare; `e` is at most a small power of `exp(deficit)` | Vacuum energy Lemma 6 (a), (b) | `originalU05AnalyticDeficitMoment851`, `OriginalU05AdaptiveNormalization851` | the factorization of `Z_A`; the small cells (19)-(21) | nobody |
| `EnergySign` | at bounded deficit `e` is not negative for large periods, uniformly in the coupling | Vacuum energy Lemma 7 (22); Sign Thm 2 | `originalU05BoundedDeficitSign_ae851` | compactness with a coupling that varies with the period | nobody |
| `RatioVolume` | `log(Z_P/Z_A)`/volume tends to 0, uniformly in the coupling | Vacuum energy (15)-(18), Prop. 2, Cor. 2 | `originalU05ActualRatioRecursion851`, `originalU05EnergyUniform_tendsto851` | the identity (16) for our lattices is a hypothesis there | nobody |

### About the fields

| Lean name | wanted | paper source | closest merged theorem | what is missing | who |
|---|---|---|---|---|---|
| `BoxFlux` | on the lattice the flux of the field named `J̄` around the field named `J` is a bounded number times `e ∫ g`. No limit theory occurs | Vacuum energy Lemma 4 (9)-(12); Trace Thm 1 (30); Algebra (23), (23b); Older fields Thm 2; Symmetry §6 | `originalU05CurrentFluxTrace851` | matrix algebra only; flux and trace are hypotheses | nobody |
| `OddCurrents` | the supercurrents are odd and `J̄` is conserved, without zero energy | Symmetry Lemma 1 (a); Both deletions (7) | `overlap_current_conservation_20261230` (#1737) | it uses the charges, so zero energy | nobody |
| `FluxAtRealTime` (closed: no lattice) | the vacuum value of `{Q̄, J}` at real time is the Euclidean flux | **no paper proof as one statement**; parts: Algebra (23), Stress Thm 1. Argument below | `actualRNGraphLaw_local` | locality only; the limit of Euclidean slices to real time | offered to upstream on #1686; write there first |

Not leaves: `Choice P.tr` is a condition on the trajectory; `choice_of_leaves` gives a trajectory with it. `Xi.SeparatedWords`,
`LatticeLeaves`, `ClosedLeaves` and `Chosen` are used as they are. Of these, `PointFunctions` and `Rotations` need `Choice P.tr` and
`BoxFlux P n` (zero Euclidean flux). They do not need the node, so there is no circle. The paper proof of `BoxFlux` does not use them.
