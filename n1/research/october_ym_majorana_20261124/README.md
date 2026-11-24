# The October Yang–Mills construction and the adjoint Majorana field

Li Botao, operator. Proofs and separately attributed AI scope reviews by OpenAI Codex. This packet continues [issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27) from scientific-ledger commit `ba08d49c2c271126511cdea26f640480ad56430b`. The pure Wilson source is the group's [October 28 submission package](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028).

## From the pure Wilson law to the gauge response

The [reconstruction](october/reconstruction.md) follows the submitted finite law, scale history, volume subsequence, reconstruction, translation Ward identity and trace coefficient. It tracks the choice of one hierarchy through the group's eight checks. The [Lean corollary](october/CommonWitness.lean) chooses the OPE reader inside the accepted witness to obtain the explicit OPE radius on the same hierarchy. The [local integrity replay](october/integrity.json) covers 9,508 submitted files, 43 review modules and four source-declaration comparisons. This receipt records source integrity. The group's [build and Comparator evidence](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/evidence) records its kernel checks.

For the Majorana response, the October curvature-kernel theorem gives three vanishing position moments after matching the zero-frequency plaquette kernel. The [derivation](october/wilson_majorana_three_moments.md) verifies its hypotheses for the full positive-mass conditional Pfaffian and for the first lifted block through zero bare mass on pulled-back coarse probes. Let $H$ be the unlifted curvature Hessian on the six plaquette planes in the Cartan probe of the derivation. Its hopping coefficients are

$$
[\kappa^4]H = 16 I_6,\qquad [\kappa^6]H = 1280 I_6 .
$$

Here the brackets extract the stated hopping power from that Hessian and $I_6$ is the six-plane identity. Two exact enumerations reproduce every entry. Compact gauge integration adds a connected covariance term. [Independent scope review](october/moment_review.md)

## Mass and compact collars

| Result | Domain and outstanding estimate |
|---|---|
| [Wilson mass probe](wilson/finite_volume_mass_probe.md) · [AI review](wilson/review.md) | At fixed finite thermal volume and sufficiently large inverse coupling the gauge-invariant probe has a unique simple zero in the signed transfer interval. The proof bounds the shift and its derivative. Control at common physical volume and identification with the local soft mass are open. |
| [Native mass probe](native/local_scalar_mass.md) · [AI review](native/review.md) | At each permitted finite cutoff the physical one-cell source has a unique zero at zero bare mass and a strictly positive lower slope bound independent of volume. The full local-action mass coefficient still requires a separate identification. |
| [Connected compact collars](collar/separated_gaussian_collars.md) · [AI review](collar/review.md) | For the first-step real gauge Gaussian, arbitrary disjoint collars and measurable local factors admit an explicit connected tree estimate, including a probability power for each hard event. Nonlinear compact reweighting and scalar normalization still enter C12. |

## Replays

Run from this directory with Python 3.

```sh
python3 -I -B october/verify_majorana_flat_response.py
python3 -I -B october/check_october_moments_independent.py
python3 -I -B wilson/verify_finite_volume_mass_probe.py
python3 -I -B native/verify_local_scalar_mass.py
python3 -I -B collar/verify_separated_gaussian_collars.py
python3 -I -B collar/verify_gaussian_forest.py
```

All six programs passed. The two moment programs agree on all 168 four-hop and 5,120 six-hop closed walks. The collar replays cover 1,360 marked controls and 759 tree-interpolation monomials. The frozen criteria award zero additional points for these finite-cutoff results.
