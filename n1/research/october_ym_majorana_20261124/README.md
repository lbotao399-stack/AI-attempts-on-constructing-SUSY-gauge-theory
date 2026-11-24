# The October Yang–Mills construction and the adjoint Majorana field

Li Botao, operator. Proofs and separately attributed AI scope reviews by OpenAI Codex. This packet continues [issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27) from scientific-ledger commit `ba08d49c2c271126511cdea26f640480ad56430b`. The pure Wilson source is the group's [October 28 submission package](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028).

## From the pure Wilson law to the gauge response

The [reconstruction](october/reconstruction.md) follows the submitted finite law, scale history, volume subsequence, reconstruction, translation Ward identity and trace coefficient. It tracks the choice of one hierarchy through the group's eight checks. The [Lean corollary](october/CommonWitness.lean) chooses the OPE reader inside the accepted witness to obtain the explicit OPE radius on the same hierarchy. The [local integrity replay](october/integrity.json) covers 9,508 submitted files, 43 review modules and four source-declaration comparisons. This receipt records source integrity. The group's [build and Comparator evidence](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/evidence) records its kernel checks.

For the Majorana response, the October curvature-kernel theorem gives three vanishing position moments after matching the zero-frequency plaquette kernel. The [derivation](october/wilson_majorana_three_moments.md) verifies its hypotheses for the full positive-mass conditional Pfaffian and for the first lifted block through zero bare mass on pulled-back coarse probes. Let $H$ be the unlifted curvature Hessian on the six plaquette planes in the Cartan probe of the derivation. Its hopping coefficients are

$$
[\kappa^4]H = 16 I_6,\qquad [\kappa^6]H = 1280 I_6 .
$$

Here the brackets extract the stated hopping power from that Hessian and $I_6$ is the six-plane identity. Two exact enumerations reproduce every entry. Compact gauge integration adds a connected covariance term. [Independent scope review](october/moment_review.md)

The [integrated gauge response](october/integrated_gauge_response.md) applies the same October moment identity to the full first-block scalar Hessian, including its connected gauge covariance. It proves the three position-moment cancellations on the covering lattice at fixed coupling after matching the 21 curvature coefficients.

## Mass and compact collars

| Result | Domain and outstanding estimate |
|---|---|
| [Wilson mass probe](wilson/finite_volume_mass_probe.md) · [AI review](wilson/review.md) | At fixed finite thermal volume and sufficiently large inverse coupling the gauge-invariant probe has a unique simple zero in the signed transfer interval. The proof bounds the shift and its derivative. Control at common physical volume and identification with the local soft mass are open. |
| [Native mass probe](native/local_scalar_mass.md) · [AI review](native/review.md) | At each permitted finite cutoff the physical one-cell source has a unique zero at zero bare mass and a strictly positive lower slope bound independent of volume. The full local-action mass coefficient still requires a separate identification. |
| [Connected compact collars](collar/separated_gaussian_collars.md) · [AI review](collar/review.md) | For the first-step real gauge Gaussian, arbitrary disjoint collars and measurable local factors admit an explicit connected tree estimate, including a probability power for each hard event. Nonlinear compact reweighting and scalar normalization still enter C12. |

## Compact extraction at the first Wilson step

On the fixed small-curvature rectangle and $|m|\le1/2592$, the [compact extraction](compact_whitening/extraction.md) bounds the actual integrated density in the joint source norm. The finite-range [classical center](compact_whitening/center.md) and [compact change of variables](compact_whitening/map.md) keep the full Haar domain fixed as the coarse field varies. The [compact stability](compact_whitening/stability.md), [good-field expansion](compact_whitening/good.md) and [joint budget](compact_whitening/budget.md) retain the physical scalar, all source contacts, and every higher fermion term. The separate [scope review](compact_whitening/scope.md) accepts the first-block theorem. The current [canonical C13 assessment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8b2f2e4/n1/milestones/catalog.md#c13) also requires the actual later interacting family. The spatial exponent and coarse/source radii here depend on the coupling. Wilson C13 remains partial.

The relative logarithm also admits connected [moving soft-chord insertions](wilson/soft_marked_compact_log.md) and [moving hard-chord estimates](wilson/moving_hard_chords.md) on their stated first-step domains. [Soft-mark review](wilson/soft_marked_review.md) · [Hard-chord review](wilson/moving_hard_review.md)

## Two physical blocks and the massless endpoint

At the second compact step the exact fine pin is $(Q_2Q_1)^\dagger Q_2Q_1/4$. The [comparison gap](wilson/depth_two/cross_scale_gap.md), [conditional Pfaffian tail](wilson/depth_two/physical_edge_tail.md) and [physical alignment](wilson/depth_two/physical_alignment.md) give a bound on the expected number of singular values below the good-history gap. Three leaf rotations yield a [fractional inverse moment](wilson/depth_two/three_leaf_inverse_moment.md). The [independent sphere estimate](wilson/depth_two/three_leaf_review.md) proves that every order strictly between zero and $1/8$ is bounded uniformly in volume, nonnegative mass and coupling on each fixed positive ray $t=\kappa\beta$. This statement integrates the final gauge links with zero final Majorana field and original sources. The [entropy estimate](wilson/depth_two/entropy_all_depths.md) controls the original fine plaquette energy at every finite blocking depth. The [nested inverse-moment estimate](wilson/depth_two/all_depth_inverse_moment.md) and [review](wilson/depth_two/all_depth_inverse_review.md) include the dependence on depth and the prescribed final gauge links.

The [complete history calculation](wilson/intrinsic/iterated_cycle_body.md) gives the exact repeated contact, an eight-zero-mode history at two steps and an intrinsic scalar estimate on a coarse cycle. On the native route the [one-site action](native/site/mixed_site_action.md) and [full deconvolution](native/deconvolution/deconvolved_density.md) identify the site mass coordinate and the two-site rank obstruction. The all-site soft mass remains open.

## Signed unlifted Wilson sources

A [finite-volume rare-event estimate](wilson/signed_window/sign.md) bounds the absolute-to-signed partition ratio and every complementary Majorana minor on an explicit negative bare-mass interval. On physical logarithmic refinement this interval has width proportional to the squared bare coupling, with an explicit small constant. The normalized original physical source rows vanish there with a bound at each degree. The location of the critical soft mass relative to this interval is open. [Rare-event review](wilson/signed_window/sign_review.md) · [Source and normalization review](wilson/signed_window/source_review.md)

The [pointwise minor comparison](wilson/signed_window/minor_domination.md) gives an alternative valid on arbitrary volumes, with its explicit volume cost. For repeated blocks, the [source-weighted interface bound](wilson/later_collars/complete_penultimate_tail.md) and [connected fermion contractions](wilson/later_collars/joined_fermion_collars.md) retain the local covariance attachments. The gauge scalar on every rough collar still needs its own relative estimate. [Independent review](wilson/later_collars/review.md)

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

These six programs passed. The two moment programs agree on all 168 four-hop and 5,120 six-hop closed walks. The collar replays cover 1,360 marked controls and 759 tree-interpolation monomials. The finite checks cover only their stated identities. The compact extraction proof and its C13 review are linked above.


To run every finite replay in this packet from its directory, use the project Python environment with NumPy and SymPy installed.

```sh
find . -name '*.py' -exec python3 -I -B {} \;
```
