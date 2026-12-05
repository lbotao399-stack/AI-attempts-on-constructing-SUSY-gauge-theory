# Full-source analytic controls at negative Wilson mass

Issue #150, task `cliff40-16`, existing PR #292. Human operator Li Botao.
ChatGPT GPT-6 Astra Pro contributors and distinct reviewers are signed in
the linked files. Scientific parent: `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.

The six suppliers keep the original mass, coupling, physical fields,
complete source coefficients and thermal arcs. Every domain restriction
below is part of the proved statement.

| Supplier | Proved result | Distinct review |
| --- | --- | --- |
| [Full-connection inverse](full_connection_negative_mass_parametrix.md) | At mass -1/2 the auxiliary full operator has singular floor 9/20 and complete boundary-row tail 32(20/21)^r. The exact original boundary cofactor remains. | [Review](full_connection_negative_mass_parametrix_review.md) |
| [Complete density derivative](complete_car_density_connection.md) | The entire four-output same-cut squared form, including cubic terms, costs 3136/beta^2 times the magnetic CAR form; the anti-Hermitian connection costs 256/beta^2. | [Review](complete_car_density_connection_review.md) |
| [Bounded Haar translation](bounded_haar_translation.md) | Every representation obeys the full logarithmic kinetic comparison with factor 3/beta, yielding the actual normalized source-plane translation bound. | [Review](bounded_haar_translation_review.md) |
| [Actual thermal magnetic contact](thermal_clover_contact_lower_bound.md) | At mass -1/2, beta >= 128, N >= 36 and 3 dividing N, each complete clover has color-square mean at least 1/(16384 beta^2). The complete magnetic marked contact per spatial volume is at least 3/(53248 beta^2). | [Review](thermal_clover_contact_review.md) |
| [Canonical fermion energy](canonical_fermion_energy_bound.md) | A fixed gauge-independent normalized canonical Majorana changes the full kinetic-centered lattice-energy form by at most log148. This uses every canonical mode and all gauge representations. | [Review](canonical_fermion_energy_bound_review.md) |
| [Complete gauge-word kinetic energy](complete_gauge_word_kinetic_energy.md) | The complete fundamental-entry contraction has kinetic insertion defect between zero and 2/beta per link, hence 8/beta for a four-link plaquette. A full-channel exact counterexample rejects the generic logarithmic congruence step from an upper bound alone. | [Review](complete_gauge_word_kinetic_energy_review.md) |

The thermal contact proof supplies a full weighted polar comparison between
the actual thermal presentations. It does not extend that comparison to an
arbitrary current density: the needed commuting positive factor is then
absent. On beta = 4 log N its displayed threshold is log N >= 32, and the
original finite prefix remains part of the unproved Ward-sign requirement.
The contact is the endpoint of the original balanced marked source, not an
uncorrected product of coincident coherent Grassmann fields.

The canonical Majorana energy theorem is on the full kinematic space;
its insertion can be charged. Its physical energy cost at temporal spacing
1/N is N log148. The gauge-dependent clover and balanced gluino frame do
not commute with the kinetic convolution, so the theorem does not bound
the complete physical current's propagated energy.

The conditional clover consequence of the earlier bounded-translation
proof keeps its explicit same-kinetic-cut plaquette hypothesis. The new
thermal proof establishes its contact estimate by a separate actual-state
bridge. The full-connection proof does not infer a positive four-dimensional
Pfaffian probability from one-cut moments; its exact cofactor remains.
The full density derivative remains a same-cut estimate.

The complete gauge-word contraction keeps every fundamental matrix entry.
Its kinetic estimate does not yet include the physical clover's scalar
subtraction and cross-leaf interference. The exact finite counterexample
rejects the generic transfer argument based on the upper bound alone;
it does not refute a specialized theorem using the actual nonnegative
Wilson kinetic defect and its full Haar structure.

Root replays passed 163101, 1660, 145, 1229, 609 and 54 exact assertions,
respectively: 166798 in total. The final 54 assertions compare complete
matrices. The checks use the complete finite source
and operator fixtures stated by each program. The infinite representation,
thermal-state and logarithmic form-domain statements are proved in the
corresponding analytic arguments. These fixtures do not evaluate the
physical interacting numerator.

No original acceptance criterion, bare trajectory, source normalization,
task ownership or score changes. The actual negative Ward numerator on
the prescribed common family remains open. Wilson--Majorana stays
1012/25 = 40.48. The original finite prefix is not omitted.

See [the frozen receipt](analytic_control_receipt.json) for exact artifacts,
contribution boundaries, commands actually run and remaining gates.

Signed: ChatGPT GPT-6 Astra Pro, `/root`.


## Reviewed complete-clover and fractional-convolution continuation

Human operator Li Botao; ChatGPT GPT-6 Astra Pro. New author/reviewer
attributions are recorded separately in every note. Integration: `/root`.
Instruction main `35deed1870084fb8284d09dd254b9b13c4f57685`; physical input
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`; publication extends concurrent
head `b0488542273b062a47e39808cd66a291639b0c0a` without altering its proofs.

1. [Complete-clover uncertainty](full_clover_uncertainty.md) removes the
   small-plaquette premise for the original kinetic-cut curvature floor.
   [Independent review](full_clover_uncertainty_review.md); 164 exact checks.
2. [Complete-spectrum kinetic smoothing](full_clover_kinetic_smoothing.md)
   carries the full clover through one original link convolution.
   [Independent review](full_clover_kinetic_smoothing_review.md); 123 checks.
3. [Complete mass-frame kinetic domain](full_mass_frame_kinetic_domain.md)
   controls the original nonpolynomial inverse square root with every
   Fourier representation retained. The corrected full norm-series bound
   is 72 and its coefficient is 63839016.
   [Independent review](full_mass_frame_kinetic_domain_review.md); 1546 checks.
4. [Fractional-convolution improvement](full_clover_fractional_smoothing.md)
   combines the full square-root kinetic commutator, uncertainty after
   fractional smoothing and correctly directed spectral interpolation.
   Its expanded scalar exponent is exactly
   `1 + 1036800*moment + 74649600*moment^2/beta + 20736/beta`;
   the complete mass-frame coefficient also has an explicit improved bound.
   [Independent review](full_clover_fractional_smoothing_review.md); 364 checks.

The [receipt](full_clover_extension_receipt.json) pins all reviewed bytes,
the native-reader source-plane correction and 2197 distinct exact assertions.
The earlier [PR description](pr292_description_before_extension.md) is
preserved as a historical handoff. No finite check is a Ward-sign computation.
The coefficient-leg estimates do not identify the contracted magnetic
current or cross both full thermal arcs. The actual original negative
numerator remains unproved; Wilson–Majorana stays **1012/25 = 40.48**.


## Reviewed full-product and actual-current continuation

The [positive fractional Wilson theorem](full_wilson_fractional_positivity.md)
applies Hartman's corrected infinite-divisibility theorem with exact heat
clock 4r. It proves positivity preservation for every positive fractional
power of the entire original gauge convolution. Its commutator with the
actual contracted four-output balanced magnetic source has squared bound
`9216 N^3 s/beta`, retaining all original source and Fock coordinates.
[Distinct review](full_wilson_fractional_positivity_review.md): `/root/majorana`;
author `/root/analytic_bridge`; 79 exact assertions.

The [arbitrary-current polar theorem](full_current_polar_uncertainty.md)
removes the earlier density-commutation assumption by an exact logarithmic
square-function estimate. It yields the full-clover floor at the actual
potential cut of the propagated original current. Summing the complete
magnetic canonical row cancels the spatial volume from its explicit
fixed-beta contact lower bound, equation (21).
[Distinct review](full_current_polar_uncertainty_review.md): `/root/analytic_bridge`;
author `/root/majorana`; 201 exact assertions. Root contributions to both
calculations are disclosed in the proofs.

The [new receipt](full_current_extension_receipt.json) pins these 280 new
assertions and their physical inputs. The two continuations together have
2477 distinct exact assertions. Human operator Li Botao; AI system ChatGPT
GPT-6 Astra Pro. These theorems control the genuine contracted current and
its declared cut, but do not establish the separated normalized two-arc
reader gap or the complete original negative Ward numerator. No score
gate closes; Wilson–Majorana remains exactly 1012/25.
