# Which data the leaves are about

`final_of_leaves` takes `P` (trajectory, renormalization, limit theories), `o` (the ordered fields of the notes at both masses), `E` (Euclidean functions and operations on labels), `D` (the massless fields of the notes with their
averaged scalar), `X` (the small torus) and `n` (names of the currents and variations). Proofs by different people fit together only if they are about the same data.

## 1. Leaves that can be proved alone, now: 32

They are closed statements, or they hold for all data with the conditions written in the leaf. A proof of such a leaf fits every later choice.

- **One theory and its vacua (12):** `LorentzFixed`, `CentralMeasure`, `SectorFibres`, `SectorCharges`, `SectorVacuum`, `Localization`, `ProductsConverge`, `FieldAtPoint`, `LimitFormBounded`,
  `JointSmearing`, `ProductsDense`, `TubeFunction`.
- **From Euclidean functions to operators (6):** `WordSpace`, `PoincareAction`, `RealTimeFields`, `CovariantCyclic`, `TubeContinuation`, `Swap`.
- **Other closed ones (9):** `ConstantPair`, `LocalWard`, `TorusSum`, `ShellLimit`, `FluxAtRealTime`, `WardAtRealTime`, `AverageClosed`, `AnalyticMoment`, `FamilyAnalysis`.
- **For all admissible lattice data (5):** `GridTranslation D.raw`, `SeamTranslation D.raw`, `ReflectedIntegral`, `FluxNonneg`, `Chessboard` (its premises contain all it needs).

## 2. Leaves about the data of the notes: 46

| group | leaves | what the data must be |
|---|---|---|
| trajectory (1) | `Grid` | spacings `a₀/q`, periods that are cut into cells of side `2 m a₀`. In `final_of_lattices` the lattices are fixed as in the notes and `Grid` is a theorem |
| fields (13) | `ContactBounded`, `FilledCellsO`, `MassComparisonO`, `ReflectionPositiveO`, `ManyFieldsO`, `PointFunctions`, `Translations`, `Rotations`, `Derivatives`, `ReflectionPositivity`, `FreeLimitLevel`, `FieldEquations`, `SectorFreeLimit` | the ordered fields `o` of the notes, for each dimension normalized at an own interior level, all lower fields subtracted, with the averaged mean as scalar; `P.R`, `D.R` the plain fields that #1884 makes from them; `E` the limit of these fields |
| small torus (8) | `SeparatedWordsO`, `EuclideanWardO`, `TwistedPair`, `PeriodicBound`, `PeriodicLimits`, `PeriodicLocal`, `NullInP`, `SameExpansion` | as above; `X.R0` the coefficients of `D.R`, `X.Z` the factor of the plus bilinear, `X.d` in the window of MG Twisted pair (1). `SeparatedWordsO` and `EuclideanWardO` are about the large torus only |
| currents and charges (9) | `ChargeScale`, `LabelAlgebra`, `ChargeSpin`, `ChargeAction`, `ChiralLabels`, `CurrentVariations`, `Reflection`, `PowerDecay`, `LogLower` | `n` the supercurrents, the axial current and the variations of the notes; the numbers `a, r, r̄` and the operators `Q, Q̄` of `P.limit` |
| ring (5) | `SpinTable`, `SquareNotClosed`, `InfinitesimalExact`, `EuclideanExpansion`, `NeutralExact` | nothing beyond the two groups before |
| partition functions (8) | `PartitionSize`, `OnePoint`, `TwistBound`, `SmallBoxes`, `CouplingRate`, `TwoBoxes`, `EnergyGrowth`, `EnergyNonneg` | one `Energy.Disk` for a family of couplings, the same for all eight: the scalar of the notes and the continuations to complex couplings. The trajectory `P.tr` comes from it (`final_of_core`) |
| energy (2) | `FluxFormula` (or `FluxFormulaHalf`), `ConservedBeside` | `n`, and that trajectory |

**Order of the choices.** First the trajectory `P.tr`. Then, for each dimension, the interior level `q_w` at which the new labels are normalized (#1905, Lemma 1), so `P.R` and `D.R`. Then the limits: a selection is a
subsequence of periods and cutoffs, and `Derivatives` says for every selection, with the same `P.R`, that all fields are fields of `P.R`. The label that replaces a lower field may depend on the selection.

## 3. Two ways to fix the data, and which one we take

- **(i) Define the fields of the notes in Lean, once.** The coefficients come out of the renormalization group flow: they invert the matrix that carries a level `q_w` to the lattice. A definition needs this flow in
  Lean, so its cost is the cost of U03/U04. Until then no leaf of part 2 could be started.
- **(ii) State the properties and prove "for all data with these properties".** The cost is small: the premises are leaves that exist already.

**We take (ii).** The routine leaves of part 2 are stated as implications: core leaves about `(P, D, E, X, n)` imply the routine leaf, for all data. Each is then a closed proposition and can be given to one person.
The core leaves stay statements about one tuple. Whoever supplies the tuple proves them for it, as one existence statement: "for almost every coupling there are data on a thinner trajectory, with a gluino mass that may be chosen then, with the core properties".
This is the premise `rest` of `final_of_core`. So only the author of the fields has to know their definition, and (i) can be done later inside the core without a change of any other leaf.

## 4. Who supplies the choices

| choice | supplied by | state |
|---|---|---|
| `Energy.Choice` | the eight leaves about `Disk` | **proved** from them and three routine leaves, for almost every coupling (`familyLeaves_of_core`, `choice_of_leaves`, `final_of_core`) |
| `FieldNodes.Chosen`, `FieldNodes.Named` | the reconstruction: take the theory that it builds and give the currents the names `n` | **proved** (`exists_named`), if the variation `n.δ` of a field that is 0 in the limit is 0 in the limit |
| `Energy.OddNames n` | the definition of `n`: the currents are odd polynomials | a definition; nothing to prove |
| `Xi.PlusName n` | the definition of `n`: `φ` is the plus bilinear | a definition; nothing to prove |
| `FieldNodes.AdjointIsReflection` | the definition of `E`: the adjoint is the time reflection of the lattice label | a definition; the leaf `ReflectionPositivity` is then about this adjoint |
| conditions inside the data types (`Trajectory.β_run`, `CouplingFamily.rate`, `Renormalization.ren_bound`, `Formulas.W_hol`, `Moves`, ...) | the author of the lattices and the fields | **to be proved for these data; they are in no list of leaves.** Table: [`lattice_gap_open_20261230`](../lattice_gap_open_20261230/README.md#conditions-inside-the-data-types) |
| `OneMap.Renorm` | the author of the fields | the symmetric map is **proved** to exist from the fields of each highest dimension (`exists_levels`: the ordered and the plain map together); the fields themselves and the levels `q_w` are part of the core |
| `a, r, r̄, Q, Q̄` of `P.limit` | the leaves about the charges | free after `Named`; `ChargeScale`, `ChargeAction` say that the choice is the right one. With `Q = 0` the choices above hold and `ChargeAction` is false |
