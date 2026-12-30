# U03 · Physical clover transport and a sharper connected scalar tail

For the same pre-inverted clover and pair prescription, the ultraviolet scalar tail starting at scale $t$ costs at most
$$
 C_B r^2 \frac{L^{-57t/100}}{1-L^{-57/100}}.
$$
The previous exponent in Scalar (5) was $11/25$. The gain follows by estimating the very same finite histories at source radii growing as $L^{0.48s}$, with the original profile norms. The bound applies to the change of the connected reading induced by those scalar terms at fixed numerator and vacuum. It requires the analytic step estimates of the pinned construction.

* [Proof](PROOF.md) gives the two directions of the pair recursion, the nonlinear induction, the localized mesh sum and the integrated quotient. It also gives sufficient subtraction orders for each range of external degrees.
* [Bare stencil and necessary attenuation](AUDIT.md) keeps the physical scale, wave factors and order of the transport matrices. See [sources](SOURCES.tsv) for the version of each public input.

## Lean entry points

Use namespace `XuGap.Sprint103`. The physical application to finite arrays and the analytic derivation of the jet error lists are in English.

| Module | Content |
|---|---|
| [Sprint103Jet](../XuGap/Sprint103Jet.lean) | `Jet.actual_jet` removes constant directions without taking an extra derivative. `Jet.diagonal_path` keeps every scale ratio, forcing and endpoint. |
| [Sprint103CloverTransport](../XuGap/Sprint103CloverTransport.lean) | `Clover.stencil`, `Clover.match_iff` and `Clover.fixed_word` give the bare conversion, the ordered inverse criterion and a necessary cumulative attenuation. |
| [Sprint103Collision](../XuGap/Sprint103Collision.lean) | `Chain.pairBound`, `liftBound`, `actualBound`, `reentry` and `scalar` propagate the budgets through every finite depth. |
| [Sprint103PhysicalTail](../XuGap/Sprint103PhysicalTail.lean) | `thresholds` and `physical_tail` combine profile order, external degree, four-dimensional mesh and the full history. |
| [Sprint103CommonVacuum](../XuGap/Sprint103CommonVacuum.lean) | `same_vacuum` and `quotient_inverse` isolate the scalar in a finite even source algebra. |
| [Sprint103ConnectedTail](../XuGap/Sprint103ConnectedTail.lean) | `connected_tail` joins the two preceding estimates for the same integrated numerator and divisor. |

**Remaining physical input.** The formalization requires the actual analytic regular and exceptional step estimates, compatible marked rosters and physical shell localization. Uniform control of the ordered forward product on a prescribed bare direction, the physical Ward normalization and terminal estimates for general connected sources remain separate. The selected divisor has a period-dependent onset. The complete absolute quotient still carries the volume price. There is no identification of auxiliary maps with the full measured tower or claim of U03 completion.
