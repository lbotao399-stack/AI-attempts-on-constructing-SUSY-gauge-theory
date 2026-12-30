# The nodes of the lattice gap theorem, split into leaves

Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686), second part.
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. December 2026 UTC. Route: adjoint overlap. Milestone: none.

`lattice_gap_statement_20261229` states the final theorem `Final` and 22 nodes that give it. Here each open node is split into **leaves**.
A leaf is one Lean proposition that one pull request could prove. `final_of_leaves` (`LatticeDag/Root.lean`) proves `Final` from the leaves.

`FinalMassless` of that package implies `Final`. `Existence` there is the full list of clauses that a limit theory satisfies; `Final` follows from it.

`final_of_core` starts from a family of couplings instead of one trajectory: it derives the condition `Choice` on the couplings from eight estimates of the partition functions.

`final_of_small` starts from smaller leaves: those that contain an estimate and routine work are split ([SPLITS.md](SPLITS.md)). It constructs the limit theories, so `Chosen`, `Named` and `AdjointIsReflection` are not among its hypotheses.

`final_of_lattices` is the same for the explicit lattices of the notes (periods `3^i`, spacings `1 / (32 · 3^j · 3^(l N))`). There `Grid` is a theorem, `CouplingShift` replaces `TwoBoxes`, and `PartitionBound` with the closed `PartitionHolomorphic` replaces `PartitionSize`.

In these theorems the hypothesis `rest` fixes the trajectory of the programme up to its gluino mass (`massless P.tr = massless (…)`): the notes choose the residual mass after the allowed cutoffs are known. The older form with the mass implies this one (`Checks/FreeMass.lean`).

Seven hypotheses of the other theorems are choices and not leaves: `Choice` (couplings and periods), `Chosen` (`P.limit` is the reconstructed theory), `Named` (which
lattice fields become the currents and the charges), `Renorm` (the renormalizations commute with the reflections and with parity, the subtracted scalar is linear and respects translations, reflections and size (`ScalarConditions`), the small torus uses the same fields at mass 0 (`atZero`), and the label of the plus bilinear is the bilinear itself times `X.Z`, exactly (`plus`)),
`AdjointIsReflection` (the adjoint of a field is its reflection in time), `PlusName` (the field named `φ` is the plus bilinear) and `OddNames` (the names of the currents are odd labels). One map for labels
of all dimensions: `one_renormalization_20261230` (#1905, paper with a Lean check of its induction). That it can be made to commute with the reflections, together with the map of
the ordered fields, is proved here (`exists_levels`).

**No leaf is proved. No analytic estimate is claimed and no score change is requested.** Proved is the step from the leaves to the nodes.

| File | Nodes |
|---|---|
| `Selection.lean`, `CompactDefs.lean` | `Compactness`: **proved** by upstream's `compactness_late` (#1741). A limit exists if the bounds hold |
| `Compact.lean` | tools: linearity, integrability, dense sets of test functions |
| `Exchange.lean` | **proved**: words with the same value under the Berezin integral; exchange of odd letters |
| `Bounds.lean` | `UniformBounds` |
| `Shift.lean`, `Scalar.lean` | **proved**: what the subtracted scalar must satisfy (translations, reflections, size), and that the translation leaf needs only words without subtraction. The conditions are a part of the choice `Renorm` |
| `Seam.lean` | the leaf `SeamTranslation D.raw`: translations on the torus across the seam, with the sign of odd fields. **Proved**: it contains `GridTranslation`; the scalar needs nothing more than `ScalarTranslation` |
| `FieldNodes.lean` | `Tie`, `NullFields`, `FieldOperators`, `GradedLocality`, `LorentzRestored`, `FieldsInSectors` |
| `Chessboard.lean` | the leaf `Chessboard`: from the bound for many fields to operator bounds, with all facts that its proof uses |
| `Recover.lean` | **proved**: facts that need not be asked in the sector leaves, from merged theorems (#1749, #1759, #1762) |
| `Charges.lean` | `Supercharges`, `CurrentMultiplet`, `AnomalyNonzero`, `StressTranslates` (with the merged theorems of #1725, #1737 and #1743) |
| `Ring.lean` | `Curl`, `RotationsOnCohomology`, `Expansion`, `Ring` |
| `PointProducts.lean` | **proved**: products of two fields at one time, from two sector leaves |
| `Mirror.lean` | **proved**: the two anomaly terms vanish together, from charge and field leaves |
| `Neutral/` | **proved**: `NeutralExpansion`, the expansion of `φφ` to the order six with a neutral coefficient, from `EuclideanExpansion` |
| `PairConstant.lean` | **proved**: the two-point function of `φ` is constant in every mixture, from four charge leaves |
| `XiPair.lean`, `XiTransfer.lean` | `XiNonzero`: from the small torus to `ξ` |
| `FreeLevel.lean` | `FreeLimitLevel`, no hypothesis of the final theorems: short distance in the form of the notes. **Proved**: it gives `FreeLimit` by integration by parts, and is equivalent to it given the other field leaves |
| `NullSectors.lean` | **proved**: `NullFields` from `SectorFreeLimit`. Copied from #2105 (GPT-6.3, operator Guo Shaoyang) |
| `PlusName.lean` | the condition `PlusName` on the list of names; **proved**: with it `φ` is the plus field |
| `Ordered/` | the notes order the letters of each field, `Final` does not. Six leaves for ordered fields and the bridge `Contact`; **proved**: they give the plain versions (`plain_of_ordered`), both maps can be chosen together (`Levels.lean`), and `MassZero` follows (`MassZero.lean`) |
| `Witness/` | **proved**: `ChargeWitness`, from the Euclidean flux of the currents and the closed leaf `WardAtRealTime` |
| `Names.lean` | the lattice names of the currents and charges; **proved**: they can be given to every reconstructed theory |
| `Energy.lean` | `VacuumEnergyZero`, from the choices `Choice`, `Named` and three leaves |
| `Energy/` | `Family.lean`: the condition `Choice` from eight core leaves about one family of partition functions and three routine leaves. `Flux.lean`, `Odd.lean`: `BoxFlux` and `OddCurrents` from `FluxFormula` and `ConservedBeside` |
| `Split/` | `final_of_small` and the 26 smaller leaves: `Fields/`, `Charges/`, `Ring/`, `Ward.lean`, `WardHalf.lean`, `FluxHalf.lean`. **Proved**: the leaves that were split, from the smaller ones, the reflection of the point functions at all different points (`Reflect.lean`), that two-point functions determine a label (`Separate.lean`), and the construction of the limit theories |
| `Split/Lattice.lean` | **proved**: `Grid` and two of three clauses of `TwoBoxes` on the lattices of the notes |
| `Split/Partition.lean` | **proved**: `PartitionSize` from its bound and a closed statement, if the partition functions on the disk are the formulas of the notes |
| `Freeze.lean` | fingerprints of all leaves, choices and final theorems (see Check) |
| `PeriodicAlgebra.lean` | **proved**: correlation functions on the small periodic torus are linear, and odd fields anticommute |
| `Symmetry.lean` | **proved**: reflections and fermion parity of lattice polynomials and labels |
| `OneMap.lean`, `SameLimit.lean`, `Renorm.lean`, `Parity.lean` | **proved**: one covariant renormalization for all dimensions (a mean over the finite group, then gluing); fermion parity of the limit is fermion parity of the labels. `Renorm` lists what is asked of the maps. Leaf: `ReflectedIntegral` |
| `Variation.lean` | **proved**: the total variation of a separated word is zero |
| `XiKernel.lean`, `XiSymmetry.lean` | `EuclideanSymmetry` of the `ξ` part |
| `RealWords.lean`, `TwistedReal.lean` | **proved**: the vacuum integral on the small torus is real |
| `Xi.lean` | `PairSaturation`, `PlusField`, `PeriodicFunctional` of the `ξ` part |
| `OneCoupling.lean` | **proved**: one coupling and one sequence of periods with vacuum energy to zero and bounded deficit |
| `SectorNodes.lean` | `Disintegration`, `SectorExpansion`, `SectorContinuation`: from the mixture to one vacuum |
| `Checks/` | small models in which leaves hold together. They test quantifiers, not physics. `Joint.lean`, `TwoVacua.lean`: the same for leaves of several files at once. `Trivial.lean`: leaves of the form "there are data such that ..." that a trivial choice of the data would prove from their conclusion. `CanonicalSize.lean`: what the clause of this name excludes |
| `Checks/LatticeModel.lean` | **proved**: a family of couplings on the lattices of the notes exists, and `CouplingShift` can hold |
| `Checks/FreeMass.lean` | **proved**: the hypothesis `rest` with the mass fixed in advance implies the present one, and every admissible mass is allowed |
| `Checks/FamilyModel.lean` | **proved**: a model of the closed statement `FamilyAnalysis`, and what a wrong scalar does to `EnergyGrowth` |
| `Checks/SeamModel.lean` | **proved**: `SeamTranslation` holds in the model of `BoundsModel`, where the fields are not 0 |
| `Checks/MeanScalar.lean` | **proved**: with the exact mean value as scalar, all clauses of `Renorm` about the scalar hold together, given a nonzero vacuum integral, the leaf `GridTranslation D.raw` and the reflection of a mean value |

[CONSISTENCY.md](CONSISTENCY.md) compares each leaf with the sentence of the notes that it formalizes: a quotation, what the Lean text says in plain words (written by
a reader who saw only the Lean text), a verdict and the difference.

[CORE.md](CORE.md) lists the leaves that need physics: what each says, its place in the notes, what is missing.

[DATA.md](DATA.md) says which leaves can be proved alone and which need the fields of the notes, and who supplies each choice.

[STATEMENTS.md](STATEMENTS.md) gives for each leaf the exact Lean proposition to prove, with its premises.

[WANTED.md](WANTED.md) has one row for each leaf: the paper proof or "no paper proof found", the closest merged theorem, what is missing, who works on
it, the attack by a reviewer who did not write the leaf, and why the leaf can be satisfied.

## Check

~~~sh
python3 n1/research/lattice_gap_dag_20261229/verify.py --map --objects DIR --jobs 8
~~~

`DIR` as in `lattice_gap_statement_20261229/README.md`. It compiles everything here and the upstream modules in `modules.txt` with `--trust=0`,
refuses `sorry` and axioms, and checks the axioms of the theorems in `theorems.txt`. `Shims/`: #1741 compiles against copies of our definitions; here its
three input modules are replaced by the definitions themselves.

**Frozen texts.** `LatticeDag/Freeze.lean` has a table with one fingerprint for each leaf, each choice and each final theorem: a hash of the statement and of all definitions below it that are
not in Mathlib. It is compiled by `verify.py` and fails if a text or a premise changes, if a hypothesis of a final theorem is not in the table, or if `final_of_nodes`, `final_of_leaves` or
`final_of_core`, `final_of_small` or `final_of_lattices` does not conclude `LatticeGap.Final`. A leaf changes only together with a note on #1686.
