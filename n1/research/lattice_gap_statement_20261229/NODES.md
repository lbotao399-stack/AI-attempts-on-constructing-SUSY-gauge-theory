# The nodes, and what they give

Status: **draft**. No node is proved here, except `VacuumNonzero`, which follows from upstream's U02 theorems (`Map/VacuumNonzero.lean`), and `ValueSquared` (`LatticeGap/ValueSquared.lean`). `LatticeGap/Nodes.lean` states them and `LatticeGap/Root.lean` proves
`existence_of_nodes` (all nodes → `Existence`) and `final_of_nodes` (all nodes → `Final`, by `GoT.gapOfTheory`).

All statements about the construction speak about one `Programme`: one family of lattices, one choice of
renormalized fields, and one limit theory `T` for each subsequence along which all correlation functions converge
(`Selection`). `T` is the mixture. It may have many vacua. `Uxx` are upstream's numbers.

## 1. Statements about every theory (no lattice)

| Node | Says | Upstream |
|---|---|---|
| `Compactness` | uniformly bounded correlation functions converge along a subsequence | part of U05 |
| `Disintegration` | a mixture is an average of theories with one vacuum, and these keep the operator clauses, with common energy bounds | U10 |
| `SectorExpansion` | the short-distance expansion holds in almost every vacuum with the same coefficients | no number |
| `SectorContinuation` | the correlation functions of the vacua continue to Euclidean points and average there to those of the mixture | no number |
| `ValueSquared` | in one vacuum `v² = ξ`, so `ξ ≠ 0` gives a condensate | no number (the note has it in Sectors, Theorem 4); **proved here in Lean** |

One false statement here would make `final_of_nodes` empty. A Claude agent that did not write them checked all five and found **all true**, by
proofs on paper from exactly the written hypotheses. In `Disintegration` the Lorentz invariance of each vacuum needs no extra hypothesis. In
`SectorExpansion` averages and countably many test functions alone are not enough: a bump that slides over the vacua has small averages
and no pointwise limit. Upstream's review pointed this out. The missing input is in the hypotheses: almost every vacuum satisfies
locality and the spectrum condition, and these make the products converge along **every** shrinking sequence. [SECTORS.md](SECTORS.md)
has the full proof on paper of both sector nodes from the written hypotheses. No uniform bound in the tube is assumed. The first
review found no contradiction between the nodes: `ξ` does not depend on the selection, and a mean-zero `φ` in the mixture fits the
values `±√ξ` in the vacua. It added the premise † to three nodes and weakened `Bounds` to large cutoffs.

## 2. Statements about the construction

| Node | Upstream | `SYM` clauses it supplies |
|---|---|---|
| `VacuumNonzero` | U02 | none; it makes the correlation function of no fields equal to 1 |
| `UniformBounds` | U03 + U04 | none; input of `Compactness` |
| `Tie` | U05 | none; `converges`, `continues`, `onto`, `dim` of `IsLatticeLimit` |
| `NullFields` | U05, only as "nonfree local observables" | none; `null` of `IsLatticeLimit` |
| `FieldOperators` | U06 | `dim_mono` `dim_finite` `dim_top` `der_dim` `star_dim` `vacuum_norm` `vacuum_trans` `field_bound` `field_star` `field_der` `field_trans` `cyclic` |
| `VacuumEnergyZero` | U10, only as "zero energy" | none; premise of the nodes marked † |
| `GradedLocality` † | U06 | `local_even` `local_odd` |
| `LorentzRestored` † | **no sentence of its own** | `rot_dim` `rot_poly` `spectrum` `vacuum_lor` `field_lor` |
| `Supercharges` † | U11 | `a_pos` `δ_dim` `charge_*` `variation` |
| `CurrentMultiplet` † | U12, U13 | `φ_*` `R_*` `J_*` `Jb_trace` `Θ_*` `chiral` `δR` `δbR` `δbJ` `δJb` `trace` `trace_mirror` `F_ne` `Fb_ne` |
| `AnomalyNonzero` † | U12 | `r_ne` `rb_ne` |
| `StressTranslates` † | U13 | `stress_charge` |
| `Curl` † | U13 | `curl_exact` |
| `RotationsOnCohomology` † | **no sentence of its own** | `rotation_trivial` |
| `Expansion` † | U13 | `expansion`, with `SectorExpansion` |
| `Ring` † | U13 | `ring`, with `SectorExpansion` |
| `XiNonzero` † | U17, split in §3 | `condensate`, with `ValueSquared` |
| `FieldsInSectors` † | U10, only as "all required spectral/invariance properties" | `field_injective`; also `NoNumber` of `Final` |

The clause `bounded` of `IsLatticeLimit` comes from the node `Disintegration`: its field `Decomposes.bounded` says it for the vacua of a decomposition,
and `existence_of_nodes` passes it on. Source: OA Schedule sectors, Theorem 3 (a), that is (5) of Schedule operators with the same constants, for each energy power `k`.

**Optional node.** `NonfreeSectors` (`LatticeGap/Nonfree.lean`): almost every vacuum is in none of three classes of free theories (`NOTES.md` §6). With the nodes above it
gives `FinalNonfree` (`finalNonfree_of_nodes`). `Final` does not need it. Two halves give it (`nonfreeSectors`):

| Half | Paper proof | Closest merged theorem |
|---|---|---|
| `RunningSectors`: in almost every vacuum the bilinears run with the logarithm of the coupling (`LogRunning`) | OA Sector Wick, Lemma 1, Lemma 2 (7), §4, at the distances `r` and `s`. We also need `2r` and `r + s`: the same proof covers them, but the note does not say so. **Two gaps.** (1) The note is about the older functional and its decomposition into clustered sectors; the node is about the limits of the common schedule and `Decomposes`. OA Schedule sectors §7 says that no relation between the two measures is shown. One has to move the bilinears with OA Older fields, Theorem 2, and repeat the variance argument for the new decomposition. (2) The note has gluino mass 0, a trajectory may have a residual mass | `originalU05WickSeparatedViolation851` (#1525): only the matrix algebra, the short-distance limits are hypotheses |
| `CumulantSectors`: in almost every vacuum some connected four-point function of the bilinears is not zero | only for the mixture (OA Running witness, Theorem 4 (31)). For almost every vacuum **no paper proof found**; OA Clustered sectors, Theorem 4 (11) has the tools | none |

"Nonfree" for the mixture gives nothing for one vacuum: a mixture of free theories is not free.

`vacuum_unique` comes from `Disintegration`. Every clause of `SYM` has a node.
The clauses about labels pass from the mixture to each vacuum by a proof (`LabelClauses.sector`), not by a node.

## 3. `XiNonzero` in parts

`LatticeGap/Xi/` splits this node and proves `xi_of_nodes` and `final_of_split_nodes`. The idea of the notes: `ξ` is the constant value of
`⟨φ(x) φ(y)⟩`. A lower bound in a growing box is hard. On a second, small torus P of fixed size, with periodic gluinos and one unit of
magnetic flux, there are exactly four zero modes and the pair is bounded below. Then the bound is carried to the large box, because
both have the same short-distance expansion.

**The two boxes have different masses.** The torus P is always exactly massless, because the zero modes exist only there. The
large box A has the mass of the trajectory, which may be a residual mass that vanishes in the limit. `PeriodicFunctional` contains the comparison of the two.
The two also need different counterterms. At mass `m` the product of the plus and the minus bilinear at one point needs the counterterm
`m a⁻³` times a bilinear. At mass zero it does not, and `m a⁻³` may diverge although `m/a → 0`. So P uses the renormalization `R0` of A at mass zero.
In a massless trajectory `R0` is that of A.
**The bilinear needs a subtraction.** Its mean value is `3a⁻³` per site for every gauge field at mass zero (`Magnetic.plus_contact`), and it
diverges. The nodes subtract the mean value in A, also inside P.

| Node | Upstream | Says |
|---|---|---|
| `PairSaturation` | U15 | on the lattice P the normalized pair lies between two positive constants |
| `PeriodicFunctional` | U16 | the correlation functions of P converge, depend only on the labels of the large box and share its expansion |
| `AuxiliaryTransfer` | U17 | no lattice: then the pair has the same constant in both |
| `PlusField` | **no number** | the `φ` of the anomaly equation is the lattice gluino bilinear times a scalar |
| `EuclideanSymmetry` | **no number** | Ward identities, rotations and the charge mod 4 for the Euclidean correlation functions |
| `TwoPointIsXi` | **no number** | no lattice: the number in the ring relation is the constant two-point function |
| `FourModes` | U14 | the four zero modes. Not used: it only serves the proof of U15, and our version is a microscopic analogue, for sizes divisible by 4 |

**One trajectory serves both choices.** OA `overlap_gap_application_dec27.md` §1 derives `ξ ≠ 0` and zero vacuum energy, from the results it cites, for the same coupling, periods
and cutoffs. It covers almost every coupling in an interval at a large reference coupling, not every coupling. So the trajectory in U03 to U05
must already be this one.

## 4. What upstream's list does not say

1. No node mentions the **tie**: that the fields of the final theory are the limits of the lattice fields.
   Without it the list would allow an unrelated theory.
2. No node says that **rotations and the Lorentz group are restored**. The residual texts of U05 and U10 mention
   a rotation input. The clauses `field_lor`, `vacuum_lor`, `spectrum` need it, and OA Schedule symmetry gets
   it only for zero vacuum energy.
3. No node says that undotted rotations act trivially on the cohomology of `Q̄` (`rotation_trivial`).
4. No node says that no field is lost beyond the free field equations, in the mixture and in almost every vacuum.
5. **Vacuum energy zero is a choice of sequence.** The notes prove it for almost every coupling in an interval, with
   periods that may depend on the coupling (OA Vacuum energy zero, Theorem 1). A trajectory fixed in advance may fail.
   So whoever fixes the common trajectory (U03 to U05) must already make this choice, although upstream lists it at U10.
6. No node says that `φ` in the anomaly equation is the lattice gluino bilinear (`PlusField`). Without it a lower bound on the lattice says
   nothing about `ξ`. The notes have mass zero here. With a residual mass in A the comparison of #1628 is needed too.
7. No node passes the short-distance expansion or the Euclidean correlation functions from the mixture to one vacuum.

## 5. Nodes of upstream that this composition does not mention

`UniformBounds` is the only thing the composition needs from U03 and U04. U14 to U16 enter only through §3.

### U07, U08, U09: a gate of upstream's route to U18

These nodes give uniform control of the small eigenvalues of the overlap operator, for the low spectrum of the gluino two-point function.
Upstream's frozen rubric makes U18 depend on U09. **They stay in the DAG as this gate**, with upstream's statements and owners.
`final_of_nodes` is an **alternate route**: it gets the gap from `GoT.gapOfTheory`, and we found no use of U09 in the listed proofs:

| Case | Finding |
|---|---|
| gluino mass 0 on each lattice | no use found in the proofs for U04, U05, U11, U12, U16, U17. Pairs of fields are removed before dividing by the Pfaffian, so no inverse appears |
| residual mass `m > 0` | the sharp comparison (U09) is not used. Simple bounds on inverse rows are used in U04 and U05. They follow from the mass and positivity |
| Lean | the conditional gap theorems and the U18 terminal theorem import nothing from these packets |

This is a reading of the listed proofs and a keyword search one level below them, not a proof. Deeper notes and the November
manuscript were not checked. It does not change the rubric, and the stronger claim D01.2 needs these nodes itself.
Whether they are redundant for the gap can be decided only when the alternate route is complete. Passages: [MAP.md](MAP.md) §3.
