# U16 · Incoming CAR and the moving retained column

Fix the microscopic history, all its choices, an ordered external list and a retained output coefficient. A spin-blind change of color frame induces an incoming mixed fermion generator. **The contacts of that generator with the output rows cancel the interior frame motion of the column.** Contacts with the external list give the action on those slots. The output roots can still rotate. The statement holds on arbitrary kets, including zero vacuum overlap.

The canonical entry point is [Chiral.bare_cancellation](../XuGap/Sprint28ChiralSlots.lean). It constructs the chiral rows from ordinary creators and removals. The theorem for arbitrary tangents is [retained_residual](../XuGap/Sprint28ChainResidual.lean). It computes the remainder from the supplied ket and column tangents. [retained_fixed](../XuGap/Sprint28MarkedOrder.lean) gives exact zero for the coordinated pure frame part with stationary roots and vanishing infinitesimal action on the external rows. [Proof and scope](PROOF.md) gives the physical identification, sign audit, repair support and quantitative residuals.

## Proof map and import order

All modules live in `XuGap.Sprint28` or its `Chiral` and `Output` namespaces. The first six form a chain. The projected-pair module needs only the first, and the window module is independent. The only external Lean imports are Mathlib modules.

| Module | Main result |
| --- | --- |
| [Sprint28IncomingCAR](../XuGap/Sprint28IncomingCAR.lean) | `incoming`, `both_orders`, `push_creator`, `mixed_transport` derive every signed external hit and the right wedge on a pulled-back coefficient. |
| [Sprint28MovingColumn](../XuGap/Sprint28MovingColumn.lean) | `generator_contact` and `generator_word` turn a finite mixed generator into row variations. `ket_plus_column` cancels the interior term in blocked-ket order. |
| [Sprint28MarkedOrder](../XuGap/Sprint28MarkedOrder.lean) | `swap_blocks` proves the degree sign. `marked_mixed` and `retained_variation` work directly in the original order with marks first. |
| [Sprint28FrameBlocks](../XuGap/Sprint28FrameBlocks.lean) | `paired_normal` cancels paired diagonal contacts. `physical_normal` converts the real skew frame generator with the correct plus and minus order. |
| [Sprint28ChainResidual](../XuGap/Sprint28ChainResidual.lean) | `residual_comp`, `residual_average` and `retained_residual` account for root, measured, column and ket terms with no intermediate frame terms. |
| [Sprint28ChiralSlots](../XuGap/Sprint28ChiralSlots.lean) | `Chiral.rows_mixed`, `Chiral.rows_anti` and `Chiral.dual_bra` derive the X identities. `Chiral.bare_cancellation` takes the canonical CAR and the filled/empty bra rules. |
| [Sprint28ProjectedPair](../XuGap/Sprint28ProjectedPair.lean) | `Output.no_contact` and `Output.graph_word` distinguish the projected particle-hole algebra. `graph_difference` checks the order and subtraction. |
| [Sprint28RepairWindow](../XuGap/Sprint28RepairWindow.lean) | `repaired_flag`, `window_integral` and `repair_sum` prove the deterministic cover and signed-sum norm bound with the actual window count. |

The analytic inputs remain the physical CAR representation, positive-support restoration, identification of the simultaneous frame curve, admissible history, coefficient envelopes and original prescribed-probe bounds. Lean proves finite algebra and the integral implication given its local bounds. The full A/P records, transverse and long-path estimates, normalization and ordered quotient construction remain outside this result. In particular the A-side estimate alone gives no P-side bound.
