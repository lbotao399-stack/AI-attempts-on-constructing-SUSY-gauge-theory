# U03-M2 — period sums, compensated pairs and the delayed heat comparison

**Result.** For a fixed separated pair, the formal period sum pays the four-dimensional root count and the cover tail without a factor of the period. The scalar multiplies the same vacuum and cancels exactly. For the remaining operator a selected vacuum floor alone leaves an explicit volume factor. A separate four-axis theorem removes the extensive exponent for the replicated heat experiment and transfers the bound after the period-specific comparison delay. Both conclusions are conditional on specific physical inputs listed below.

The reference is public commit `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. See [the proof and source review](PROOF.md) and [the line and blob inventory](SOURCES.tsv). The adjoint-overlap analytic claims in C17 and C18 already include the delayed estimate for their own test class. U03 asks for the physical formal supplier. This packet implements intermediate estimates and makes no score or full construction claim.

## Lean entry points

All declarations below are in `XuGap.Sprint22`. The only dependencies are the listed Mathlib modules and the other files in this packet. Importing `XuGap.Sprint22BirthDelay` loads both branches.

| File | Main use |
| --- | --- |
| [Sprint22PeriodMesh](../XuGap/Sprint22PeriodMesh.lean) | Integer windings, modulo projection and a four-coordinate root count on the same product type as U01 |
| [Sprint22LocalizedCover](../XuGap/Sprint22LocalizedCover.lean) | `Layer.cover_tail`, actual summability at every root and `Layer.total_le` |
| [Sprint22ScalarTail](../XuGap/Sprint22ScalarTail.lean) | `scalar_period_tail` with the exact exponent in Scalar (5) |
| [Sprint22TwoMarkCluster](../XuGap/Sprint22TwoMarkCluster.lean) | `two_mark_period_sum` for separated supports at arbitrary finite sets of scales |
| [Sprint22CompensatedPair](../XuGap/Sprint22CompensatedPair.lean) | Bochner integral, scalar cancellation and ket bound against one vacuum |
| [Sprint22TerminalRows](../XuGap/Sprint22TerminalRows.lean) | Convergent Banach-valued rows and the ordered connected plus disconnected terminal operator |
| [Sprint22PeriodEstimate](../XuGap/Sprint22PeriodEstimate.lean) | **`marked_period_estimate`** for the original quotient with one common compensation |
| [Sprint22SelectedCutoffs](../XuGap/Sprint22SelectedCutoffs.lean) | `selected_cutoffs` for fixed retained periods and one diagonal retaining all earlier onsets |
| [Sprint22SlabRun](../XuGap/Sprint22SlabRun.lean) | Cyclic growth of a run and a supremum argument on arbitrary decorated states |
| [Sprint22ReflectedAxis](../XuGap/Sprint22ReflectedAxis.lean) | Occupation conservation, rescaling and one full even circular axis |
| [Sprint22FourAxisHeat](../XuGap/Sprint22FourAxisHeat.lean) | **`heat_occupation`** for any occupancy mask on the literal four-dimensional tile grid |
| [Sprint22DelayedHeat](../XuGap/Sprint22DelayedHeat.lean) | **`heat_return`** and `delayed_single_tile` with separate comparison and physical readings |
| [Sprint22BirthDelay](../XuGap/Sprint22BirthDelay.lean) | **`eventual_heat_delay`** at the prescribed integer birth on any increasing depth sequence |

## Remaining physical work

1. Identify the selected all-four-antiperiodic U01 numerator and integrated vacuum with the two compensated integrals in `marked_period_estimate`. Supply the actual grouped costs, descendants, root budgets after any other losses, operator decomposition with its source order and phase, integrability and common ket and vacuum estimates. The proof of the incoming two-mark gain and the blocking recursion lies upstream.
2. For the volume-independent return, construct the reflected family of decorated states closed under every required cut. Verify the heat Cauchy inequalities with joint draws, the extensive replicated estimate, comparison on **every** reachable array, and the microscopic return error. The heat and physical vacua each normalize their own integral. These conditions are stronger than a one-array comparison.
3. A gain for a particular separated difference survives the replicated estimate only when the **rescaled** family obeys its hypotheses. AP Radius controls the prescribed source class. It gives no automatic bound for the entire local operator unit ball, arbitrary cutoff-dependent insertions, or all volumes at a fixed spacing.
