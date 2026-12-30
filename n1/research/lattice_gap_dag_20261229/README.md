# The nodes of the lattice gap theorem, split into leaves

Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686), second part.
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. December 2026 UTC. Route: adjoint overlap. Milestone: none.

`lattice_gap_statement_20261229` states the final theorem `Final` and 22 nodes that give it. Here each open node is split into **leaves**.
A leaf is one Lean proposition that one pull request could prove. `final_of_leaves` (`LatticeDag/Root.lean`) proves `Final` from the leaves.

`final_of_family` starts from a family of couplings instead of one trajectory: it derives the condition `Choice` on the couplings.

Five hypotheses are choices and not leaves: `Choice` (couplings and periods), `Chosen` (`P.limit` is the reconstructed theory), `Named` (which
lattice fields become the currents and the charges), `Renorm` (the renormalizations commute with the reflections and with parity, the subtracted scalar is linear and respects translations, reflections and size (`ScalarConditions`), the small torus uses the same fields at mass 0 (`atZero`), and `P.R` carries the plus bilinear) and
`AdjointIsReflection` (the adjoint of a field is its reflection in time). The notes write one prescription for each highest dimension; that one covariant
map exists is proved from their properties (`exists_one`).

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
| `PairConstant.lean` | **proved**: the two-point function of `φ` is constant in every mixture, from four charge leaves |
| `XiPair.lean`, `XiTransfer.lean` | `XiNonzero`: from the small torus to `ξ` |
| `Names.lean` | the lattice names of the currents and charges; **proved**: they can be given to every reconstructed theory |
| `Energy.lean` | `VacuumEnergyZero`, from seven leaves and the choices `Choice` and `Named` |
| `PeriodicAlgebra.lean` | **proved**: correlation functions on the small periodic torus are linear, and odd fields anticommute |
| `Symmetry.lean` | **proved**: reflections and fermion parity of lattice polynomials and labels |
| `OneMap.lean`, `SameLimit.lean`, `Prescriptions.lean`, `Parity.lean` | **proved**: one covariant renormalization for all dimensions, from the prescriptions of the notes (a mean over the finite group, then gluing); fermion parity of the limit is fermion parity of the labels. Leaf: `ReflectedIntegral`. `Prescriptions` lists what the notes give; the prescriptions are not defined in Lean yet |
| `Variation.lean` | **proved**: the total variation of a separated word is zero |
| `XiKernel.lean`, `XiSymmetry.lean` | `EuclideanSymmetry` of the `ξ` part |
| `RealWords.lean`, `TwistedReal.lean` | **proved**: the vacuum integral on the small torus is real |
| `Xi.lean` | `PairSaturation`, `PlusField`, `PeriodicFunctional` of the `ξ` part |
| `OneCoupling.lean` | **proved**: one coupling and one sequence of periods with vacuum energy to zero and bounded deficit |
| `SectorNodes.lean` | `Disintegration`, `SectorExpansion`, `SectorContinuation`: from the mixture to one vacuum |
| `Checks/` | small models in which leaves hold together. They test quantifiers, not physics. `Joint.lean`, `TwoVacua.lean`: the same for leaves of several files at once. `Trivial.lean`: leaves of the form "there are data such that ..." that a trivial choice of the data would prove from their conclusion. `CanonicalSize.lean`: what the clause of this name excludes |
| `Checks/SeamModel.lean` | **proved**: `SeamTranslation` holds in the model of `BoundsModel`, where the fields are not 0 |
| `Checks/MeanScalar.lean` | **proved**: with the exact mean value as scalar, all clauses of `Renorm` about the scalar hold together, given a nonzero vacuum integral, the leaf `GridTranslation D.raw` and the reflection of a mean value |

[WANTED.md](WANTED.md) has one row for each leaf: the paper proof or "no paper proof found", the closest merged theorem, what is missing, who works on
it, the attack by a reviewer who did not write the leaf, and why the leaf can be satisfied.

## Check

~~~sh
python3 n1/research/lattice_gap_dag_20261229/verify.py --map --objects DIR --jobs 8
~~~

`DIR` as in `lattice_gap_statement_20261229/README.md`. It compiles everything here and the upstream modules in `modules.txt` with `--trust=0`,
refuses `sorry` and axioms, and checks the axioms of the theorems in `theorems.txt`. `Shims/`: #1741 compiles against copies of our definitions; here its
three input modules are replaced by the definitions themselves.
