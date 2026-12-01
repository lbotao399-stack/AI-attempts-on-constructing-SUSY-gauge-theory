# Thermal sign control and connected first-block mass response

This is a reviewed follow-up to [PR 183][input] on the Wilson–Majorana route toward [Stage 45][stage]. It keeps the original thermal Wilson matrix and distinguishes the Gaussian reference, the exact conditional arithmetic-average Wilson law, and the actual tagged October law. The baseline for the established compact-law input is [main 1393f147][base]. Authoring and separate checking were performed by OpenAI Codex under the requesting collaborator.

| Interface | New calculation | Remaining estimate |
|---|---|---|
| C14 | [Thermal kinetic gap](thermal_gap.md). In the transverse Gaussian reference, \(g\sqrt{N\log N}\to0\) gives the full signed canonical envelope simultaneously on every bounded mass interval \(m/g^2\). This includes the one-loop critical coefficient and permits an indefinite Hermitian low Schur form. | Physical compact envelope-weighted control at logarithmic coupling. |
| C14 | [Rare transverse pulses](gaussian_log_band_obstruction.md). At \(\rho\) of order \(1/\sqrt{\log N}\), the quadratic Schur coefficient has order-one upward deviations in operator norm. Translated-packet deviations have scale \(\rho^2\log N\). | Nonlinear lower-tail control that can accommodate localized deviations. |
| B08 | [Conditional slope](b08_conditional_slope.md). At fixed admissible retained links, the exact compact fine-law mass covariance is \(O(g^2(\delta+g)^2)\) after summation, up to winding corrections. At \(\delta=O(g)\) the same-sea scalar mass has a simple \(O(g^2)\) root on a logarithmic path. | The covariance of conditional means over coarse fields and matching to the physical thermal Ward root. |
| C15 | [Actual October conditional law](october_curved_covariance.md). Uniform simultaneous moments and exponential pair covariance for the exact tagged first bare block at fixed retained curvature \(\delta\le g\), with arbitrary holonomies. On [the identity fiber](october_identity_covariance.md), a smooth field also disproves direct volume-uniform comparison with the arithmetic-average kernel. | Coarse fields outside the conditional domain and full iterative output membership. |
| B08/C15 | [October scalar root](october_scalar_root.md). The exact tagged law on the same curved conditional domain gives a unique simple same-sea scalar mass root, with a volume-uniform \(O(g^4)\) connected slope correction up to winding errors. | An interacting physical trajectory and control of the retained gauge integration. |
| C15 | [Fixed-degree connected sources](october_fixed_degree_sources.md). All exact fine and retained source coefficients at each fixed degree have a volume-uniform rooted spatial sum in the actual bare October conditional law. | A common analytic radius and physical rescaling for the complete output. |

The canonical milestone count remains 40/100. The scope and finite replay are recorded in [review.md](review.md).

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/183
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
[base]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1393f147044ca7e3357b55e805cbdd4beca172c6
