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

On the fixed small-curvature rectangle and $|m|\le1/2592$, the [compact extraction](compact_whitening/extraction.md) bounds the actual integrated density in the joint source norm. The finite-range [classical center](compact_whitening/center.md) and [compact change of variables](compact_whitening/map.md) keep the full Haar domain fixed as the coarse field varies. The [compact stability](compact_whitening/stability.md), [good-field expansion](compact_whitening/good.md) and [joint budget](compact_whitening/budget.md) retain the physical scalar, all source contacts, and every higher fermion term. The separate [scope review](compact_whitening/scope.md) accepts the first-block theorem. The spatial exponent and coarse/source radii here depend on the coupling. The [subsequent canonical assessment](../../milestones/connected40_upstream_review.md) credits C12 and C13 on the total reviewed evidence and records Wilson–Majorana at 40/100.

The relative logarithm also admits connected [moving soft-chord insertions](wilson/soft_marked_compact_log.md) and [moving hard-chord estimates](wilson/moving_hard_chords.md) on their stated first-step domains. [Soft-mark review](wilson/soft_marked_review.md) · [Hard-chord review](wilson/moving_hard_review.md)

## Two physical blocks and the massless endpoint

At the second compact step the exact fine pin is $(Q_2Q_1)^\dagger Q_2Q_1/4$. The [comparison gap](wilson/depth_two/cross_scale_gap.md), [conditional Pfaffian tail](wilson/depth_two/physical_edge_tail.md) and [physical alignment](wilson/depth_two/physical_alignment.md) give a bound on the expected number of singular values below the good-history gap. Three leaf rotations yield a [fractional inverse moment](wilson/depth_two/three_leaf_inverse_moment.md). The [independent sphere estimate](wilson/depth_two/three_leaf_review.md) proves that every order strictly between zero and $1/8$ is bounded uniformly in volume, nonnegative mass and coupling on each fixed positive ray $t=\kappa\beta$. This statement integrates the final gauge links with zero final Majorana field and original sources. The [entropy estimate](wilson/depth_two/entropy_all_depths.md) controls the original fine plaquette energy at every finite blocking depth. The [nested inverse-moment estimate](wilson/depth_two/all_depth_inverse_moment.md) and [review](wilson/depth_two/all_depth_inverse_review.md) include the dependence on depth and the prescribed final gauge links.

The [complete history calculation](wilson/intrinsic/iterated_cycle_body.md) gives the exact repeated contact, an eight-zero-mode history at two steps and an intrinsic scalar estimate on a coarse cycle. On the native route the [one-site action](native/site/mixed_site_action.md) and [full deconvolution](native/deconvolution/deconvolved_density.md) identify the site mass coordinate and the two-site rank obstruction. The all-site soft mass remains open.

## Signed unlifted Wilson sources

A [finite-volume rare-event estimate](wilson/signed_window/sign.md) bounds the absolute-to-signed partition ratio and every complementary Majorana minor on an explicit negative bare-mass interval. On physical logarithmic refinement this interval has width proportional to the squared bare coupling, with an explicit small constant. The normalized original physical source rows vanish there with a bound at each degree. The location of the critical soft mass relative to this interval is open. [Rare-event review](wilson/signed_window/sign_review.md) · [Source and normalization review](wilson/signed_window/source_review.md)

The [pointwise minor comparison](wilson/signed_window/minor_domination.md) gives an alternative valid on arbitrary volumes, with its explicit volume cost. For repeated blocks, the [source-weighted interface bound](wilson/later_collars/complete_penultimate_tail.md) and [connected fermion contractions](wilson/later_collars/joined_fermion_collars.md) retain the local covariance attachments. The gauge scalar on every rough collar still needs its own relative estimate. [Independent review](wilson/later_collars/review.md)

## Signed sources, the mass tuning, and the second physical block

The [separated-source estimate](wilson/signed_window/separated_odd.md) bounds every original odd–odd contraction, including the bare clover supercurrent at positive separation and its polynomially bounded local mixing terms. A nonzero limiting separated pairing requires a negative mass shift with the explicit lower bound in (4). The [positive local gauge law](wilson/signed_window/local_gauge_law.md) controls the signed vacuum partition and every fixed source degree. A [strictly positive polynomial gauge action](wilson/signed_window/soft_gauge_law.md) has the same accuracy and a uniform per-site bound of order $1+\log N$ on the stated physical refinement. A separate [smooth box construction](wilson/signed_window/smooth_box_gauge_law.md) keeps the box-local penalties explicit. [Box normalization review](wilson/signed_window/smooth_box_review.md) The [unlifted spectral estimate](wilson/signed_window/unlifted_spectral_tail.md) gives a volume-independent singular-value density bound and stretched-exponential propagation for nonnegative bare mass. [Odd-source review](wilson/signed_window/separated_odd_review.md) · [Spectral review](wilson/signed_window/unlifted_spectral_review.md)

The complete first-block thermal quadratic has a [unique signed-mass zero](wilson/mass_root/one_step_mass.md). The [two-plaquette bound](wilson/mass_root/mass_lower.md), [Clifford-channel comparison](wilson/mass_root/c13_mass_bridge.md), [one-loop finite-field calculation](wilson/mass_root/one_loop_triple.md), and [physical one-loop coefficient](wilson/mass_root/physical_one_loop.md) distinguish this zero from the still undetermined all-scale critical mass. On logarithmic physical refinement its magnitude divided by the squared bare coupling has a limit at least $27/13888$. This first-block zero lies outside the proved signed-source window. The [zero-momentum identity](wilson/mass_root/zero_momentum_triple.md) sets the spatial triple to zero at one loop on the periodic constant mode. On the physical thermal sequence the residual dimensionless triple has magnitude at most $C g_N^4$. [Mass-chain review](wilson/mass_root/mass_chain_review.md)

The [two-block compact integral](actual_later/two_physical_blocks.md) gives the full scalar, all 68 extracted coefficients and the complete source remainder at the second output. Its proof uses the nested $9^4$ fine cell and keeps the repeated contact $4/9$. [Two-block review](actual_later/review.md)

The [complete gauge history](history_scalar/physical_history_coercivity.md), [layered reference](history_scalar/layered_ordered_reference.md), and [local commutator estimate](history_scalar/local_commutator_coercivity.md) give scalar coercivity on their respective gauge domains. The [first-block stationary response](stationary_response/one_loop_response.md) retains the normalized 81-path Haar factor and the lifted fermion determinant. The [normalized history Hessian](gauge_running/normalized_history_hessian.md) computes the Haar contribution to the curvature-quadratic term. The [integrated gauge Hessian](gauge_running/integrated_kinetic_bound.md) and [next fermion precision](gauge_running/next_fermion_precision.md) control the actual incoming quadratic forms at the second step. The [one-edge obstruction](gauge_running/center_flip_obstruction.md) proves that the canonical reference and the 21 running curvature rows cannot satisfy the two input bounds simultaneously: a single center link costs 48 in the reference and at most 8 in the physical kernel. Two nonzero transverse momenta fix the reference stiffness. The [constant-flux calculation](gauge_running/constant_flux_obstruction.md) also tests nonlinear terms on a smooth chart. [Independent center-flip review](gauge_running/center_flip_review.md) · [Input parameters](gauge_running/next_input_parameters.md) The [two-slice transfer law](wilson/signed_window/antipodal_transfer.md) is positive at signed mass for arbitrary joint gauge tests of two antipodal time slices. [Scalar review](history_scalar/review.md) · [Stationary response review](stationary_response/review.md) · [Integrated moments review](october/integrated_review.md)

## Signed source normalization and the physical mass

The [prescribed-terminal estimate](wilson/signed_window/prescribed_terminal_sources.md) retains all original source degrees on a negative interval of width proportional to $g^4$ at every depth. At fixed positive terminal resolution, the [finite-rank comparison](wilson/signed_window/physical_terminal_window.md) recovers the unpinned interval of width proportional to $g^2$. The [complete source norm](wilson/signed_window/physical_contact_norm.md) controls the connected source polynomial after removing its exact terminal contact. The pin gives a [sharp inverse fifth-power spatial tail](wilson/signed_window/pinned_propagation.md). [Conditional normalization review](wilson/signed_window/prescribed_terminal_review.md) · [Resolution and propagation review](wilson/signed_window/pinned_propagation_review.md)

The [unconstrained thermal center limit](wilson/mass_root/thermal_center_limit.md) gives the pure Wilson fixed-volume partition scale $g^{9V-3}\log(1/g)$ for $V$ fine sites, an equal mixture of the sixteen central holonomies, and the full original signed free-thermal source limit. The [fixed-volume sign estimate](wilson/mass_root/thermal_negative_weight.md) bounds the negative-Pfaffian contribution uniformly in the signed mass. [Center-limit review](wilson/mass_root/thermal_center_limit_review.md) The [unpinned short-path mass condition](wilson/mass_root/unpinned_local_mass.md) has a unique simple zero on each sufficiently weakly coupled fixed thermal torus. The [on-shell perturbative calculation](wilson/mass_root/taniguchi_mass.md) recovers the one-loop mass shift in Taniguchi's conventions. Two interval calculations enclose its positive coefficient in the paper's units between 51.434711787860 and 51.434711789809. [Quadrature proof](wilson/mass_root/ward_mass_quadrature.md) · [Independent quadrature and normalization review](wilson/mass_root/ward_mass_quadrature_review.md)

The [full-time source estimate](wilson/signed_window/full_time_restricted_sources.md), [temporal plaquette insertions](wilson/signed_window/temporal_plaquette_transfer.md), [local singlet terms](wilson/signed_window/local_forest_transfer.md) and [forest review](wilson/signed_window/transfer_forest_review.md) use the original signed physical thermal trace. The [static-sector comparison](wilson/signed_window/static_spatial_transfer.md) relates the complete adjoint partition ratio to a second spatial spin structure. The [screening calculation](wilson/signed_window/static_screening.md) tests local gauge and matter frames in the actual electric transfer.

## The variational action and a flat thermal resonance

The [complete compact variational action](gauge_running/variational_history.md) gives the leading scalar on arbitrary terminal fields and the [same exponential rate for every absolute source tensor norm](gauge_running/absolute_variational_sources.md). Its [constant-curvature minimum](gauge_running/variational_constant_curvature.md) and [finite-depth stationary expansion](gauge_running/finite_depth_integrated_saddle.md) retain the full gauge normalization and signed Majorana determinant on their stated domains. The [guarded coordinate change](compact_whitening/guarded_whitening.md) gives a fixed coarse analytic neighborhood about a real base. The [terminal force identities](gauge_running/terminal_force_cumulants.md) bound the signed connected response integrated against smooth tests on distinct outgoing links. [Variational review](gauge_running/variational_history_review.md) · [Finite-depth expansion review](gauge_running/finite_depth_integrated_saddle_review.md)

At a flat half-turn temporal holonomy on a torus with one terminal cell, eight [thermal gluino modes](gauge_running/flat_thermal_resonances.md) become singular at bare mass $-2/(3^j-1)$ after $j$ blocks. Integration over all the earlier gauge fields gives a normalized degree-eight coefficient growing as $g^{-4}$ at fixed depth. [Leaving those eight modes unintegrated](gauge_running/resonant_eight_mode_chart.md) gives a bounded quadratic-plus-quartic effective polynomial across the resonance and reproduces all 256 exterior coefficients on the transverse terminal spinors. [Resonance review](gauge_running/flat_thermal_resonances_review.md) · [Eight-mode integration review](gauge_running/resonant_eight_mode_chart_review.md)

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
