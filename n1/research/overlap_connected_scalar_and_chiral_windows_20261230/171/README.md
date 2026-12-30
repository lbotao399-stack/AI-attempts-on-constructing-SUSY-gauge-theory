# Fixed windows in the mixed chiral terminal logarithm

For each fixed integer radius $R\ge0$, the fourth and sixth rooted terminal sums have the following leading terms in the **original physical units**.

| Total order $k$ | Complex sum on the box | Sum of absolute values on the box |
| --- | --- | --- |
| 4 | $-2\xi^2(2R+1)^9$ | $2\lvert\xi\rvert^2(2R+1)^9$ |
| 6 | $16\xi^3(2R+1)^{15}$ | $16\lvert\xi\rvert^3(2R+1)^{15}$ |

At either order the error is less than $C_k+\epsilon$ on the ordered tails for every $\epsilon>0$. The constant comes from the extracted scalar alone. The theorem controls the **sum of the pointwise absolute errors**, so every subwindow works at the same onset. With $\xi\ne0$ either order by itself forces the absolute sum over the whole roster to escape any fixed budget. The fixed-window hypotheses allow a vanishing average over that roster.

[Proof](PROOF.md) derives these statements, a finite error bound and two tests of the order of quantifiers. [Source review](AUDIT.md) distinguishes the physical input, the terminal row estimates and the integrated source coefficient. [Source inventory](SOURCES.tsv) pins the readings. This is a conditional obstruction to an additional uniform rooted estimate. The interacting physical suppliers and the nonzero scalar remain external.

## Lean entry points

Import [XuGap.Sprint171TerminalWindow](../XuGap/Sprint171TerminalWindow.lean) for the complete package in namespace `XuGap.Sprint171`. The core asymptotic results alone require [Sprint171Margin](../XuGap/Sprint171Margin.lean). Both use the exact seven [Sprint110 dependencies](../110/README.md). No source from the public Ward-sector chain is required to elaborate these implications.

| Module | Main declarations |
| --- | --- |
| [Extraction](../XuGap/Sprint171Extraction.lean) | `conv_assoc`, `jet_unique`, `Split.extract` derive the terminal identity from the two factors. |
| [MixedJet](../XuGap/Sprint171MixedJet.lean) | `Selected.mean_zero`, `unscaled_moment`, `mixed_jet`, `Selected.full_limit` work directly with $\xi$. |
| [Grid](../XuGap/Sprint171Grid.lean) | `box_card`, `roster_card`, `distinct_cells`, `subwindow_estimate` count distinct relative placements and bound every subwindow. |
| [Window](../XuGap/Sprint171Window.lean) | `Selected.box_error`, `fourth`, `sixth` prove the sharp fixed-box scaling with a common error budget. |
| [Margin](../XuGap/Sprint171Margin.lean) | `escapes` works at either order. `shared_margin` applies the positive Ward-sector margin to both on one pair of tails. |
| [Perturbation](../XuGap/Sprint171Perturbation.lean), [Finite](../XuGap/Sprint171Finite.lean) | `perturbation`, `CloseTable.sharp`, `finite_error` give both exact error polynomials by inverting the reference moments. |
| [Truncation](../XuGap/Sprint171Truncation.lean), [NoVolume](../XuGap/Sprint171NoVolume.lean) | `Test.truncated_jet`, `Test.exact_budget`, `Test.no_density` evaluate an explicit countermodel. |
| [TerminalWindow](../XuGap/Sprint171TerminalWindow.lean) | `finite_lower`, `tenth`, `Test.counterexample` give a finite numerical threshold and the concrete two-point probability space. |
