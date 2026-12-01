# Actual stationary scalar, complete energy reserves and rough fermion sources

24 November 2026, Pacific date. Human operator: Li Botao.
Authoring and separately attributed reviewing AI agents:
ChatGPT, GPT-6 Astra Pro.
Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).
Task: stage45-physical-closure-20261124.

Canonical input: 8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.
Branch: codex/n1-stage45-energy-20261124.
The [work packet](work_packet.md) records the unchanged regulator,
original source family and concurrent ownership.
Publication also preserves the concurrent Issue 92 / PR 93 merge
at 6ff25ddf413ac4525122118588276d11563001b6, with its exact sixteen
research files and three coordination updates. The original
mathematical inputs are unchanged.

This continuation proves actual scalar and source estimates needed
between the accepted compact component and the next physical step.
The preceding 66-file packet and its manifest remain unchanged.
Map 1.0.0 remains at Wilson–Majorana **40/100**; the full B08,
C14 and C15 statements have not been established.

## 1. The actual normalized scalar minimum

For the original mean of 81 ordered paths, write
\(a=\sqrt{\det M}\), \(q=\operatorname{Tr}(\bar U^{-1}M)/2\)
and \(t=4/g^2\), exactly as in
[the complete variational comparison](variational_scalar_comparison.md).
Its normalized finite-width kernel potential satisfies globally
\[
 V_g=4(1-q)+g^2\log Z(ta)-g^2\log Z(t),\qquad
 4(a-q)\le V_g\le4(1-q)\le8.
\]
The denominator is retained, including fields with \(a=0\).
Exact noncommuting word fillings give
\[
 \sum_{X,\mu}\|M-P_0\|_{\rm op}^2\le12S_W(U),\qquad
 \sum_{X,\mu}\|\bar U-P_0\|_{\rm op}^2
       \le48S_W(U)+\sum V_g,
\]
and
\[
 S_W(\bar U)\le7501S_W(U)+156\sum V_g.
\]
For the actual canonical positive incoming family,
\(cS_W\le S_j^+\le C_{\rm gauge}S_W\), this proves
\[
 \boxed{\frac c{7501}S_W(\bar U)
 \le\min_U\mathcal S_j(U;\bar U)
 \le9C_{\rm gauge}S_W(\bar U).}
\]
The constants are uniform in starting free-family depth, compatible
volume and allowed holonomies. The comparison itself holds for every
\(g>0\). It does not assert constants uniform under indefinitely
iterating this minimum as a new incoming family.

The [total-action chart proof](step/global_minimum_stationary_chart.md)
first identifies this minimum with the analytic stationary value on
an explicit total-action domain. It derives the exact forest-relative
bound
\[
 \max_e\|U_e^{\rm forest}-E_e(\bar U)\|_{\rm op}^2
 \le\frac{1026C_{\rm gauge}}c S_W(\bar U)
\]
for every minimizer, and proves pointwise Hessian convexity in the
stationary chart. Its fixed-terminal flat radius displays its volume
dependence explicitly.

For \(0<g\le1/4\), the stronger
[small-curvature global-minimum proof](scalar/global_stationary_minimum_small_curvature.md)
uses the complete existing guarded map, its real degree-one cycle,
and the centered-tail limit. On the same explicit volume-uniform
small-curvature domain as the admitted canonical-input component,
\[
 \boxed{\mathcal S_j(F(v);\bar U)
       -\mathcal S_j(U_{*,j}(\bar U);\bar U)
 \ge\frac{511h}{256\pi^2}\sum_e|v_e|^2.}
\]
Here \(h=c/13632\), with the same incoming gauge comparison constant.
Every compact configuration has a preimage under that real map.
Consequently the actual finite-width global minimum equals the
complete analytic stationary value throughout this domain. The
constant and the domain are uniform in starting canonical depth and
volume. This strengthens the total-action identification without
asserting that later interacting physical scalar inputs belong to
the canonical family.

## 2. The actual next-step scalar compensation

[The force and energy calculation](scalar/actual_scalar_force_and_energy.md)
retains the entire stationary value, the whole fine-linear term and
every higher coefficient of the generated scalar compensation.
At the actual next canonical stationary field its complete rooted
force obeys
\[
 \lambda_{\rm root}
 \le\frac{489\mathcal M_Sr^2}{\tau^3}
                  +\frac{80g^2r}{\tau^2}.
\]
For \(r=r_cg^{3/4}\), the complete linear primitive in the scaled
Gaussian variables \(v=g\phi\) contains \(\lambda_{\rm root}/g\),
with powers \(g^{1/2}\) and \(g^{7/4}\).
The completed-square constant is retained.

The [exact second-step calculation](scalar/actual_second_step_force.md)
shows why that linear term cannot be silently removed. The complete
canonical scalar compensation has cubic force
\[
 \frac1{4679787297325}
 (6636088642,-1007417916,6636088642,
  -6636088642,1007417916,-6636088642)
\]
on the stated six-site background evaluation. The original full
field space is retained; the separate full-space stationarity
checks are part of its input and replay.

[The pair-reserve proof](scalar/pair_reserve_centered_exponential.md)
then bounds the **entire centered exponential**, using the actual
ordinary rooted energy norm. Every fine monomial is assigned once
to its first pair of fine-link occurrences. All other fine variables,
remote mean supports and original pair tags remain.

With the constants defined in that proof,
\[
 \epsilon_{\rm pair}\le
 \frac{4e^{12\kappa_0/\delta_0}}{\kappa_0}
           \lambda_{{\rm centered},{\rm root},4a},
\qquad
 \lambda_{{\rm centered},{\rm root}}
 \le\frac{163\mathcal M_S(2r+r_{\rm fixed})}{\tau^3}
                            +\frac{60g^2}{\tau^2}.
\]
Explicit choices of \(r_{\rm fixed}\) and \(g\) make this smaller
than any prescribed positive primitive allocation.
The old, linear, pair and centered-current reserves, with the same
constants chosen for their joint use, satisfy
\[
 p\sum W_i\le\frac{382}{2048}\delta_0I<\frac{\delta_0}{2}I,
 \qquad
 \text{compact energy cost}\le
 \frac{445h}{8192\pi^2}<\frac h{16\pi^2}.
\]
This closes the former exponential-assembly gap on the stated flat
intermediate tube. Extension of this generated compensation to the
whole intrinsic curved input and its normalized rough complement
remains a separate physical estimate.
The scalar difference uses the same reference coupling. A changed
next coupling retains the exact additional term
\((g^2/g_{j+1}^2-1)S_{j+1}^+\), with its own required bound.

## 3. The complete rough fermion sector

[The good-compression theorem](sources/collared_good_compression.md)
constructs an actual principal inverse after an explicit collar,
with every original spinor and adjoint color coordinate retained:
\[
 \operatorname{Re}\mathcal A_G\ge
 \frac1{27\pi^2L(L-1)}I.
\]
Its finite-polynomial inverse plus complete long-word series gives
coefficientwise compact suprema with all endpoint and background
supports. The cut geometry is fixed in analytic differentiation;
physical membership footprints are separately charged.

[The rough Berezin attachment](sources/rough_berezin_attachment.md)
keeps the full unnormalized rough polynomial at singular matrices,
its scalar coefficient, all source contacts and higher interactions.
No physical rough inverse is used.

[The positive rough-diagonal reference](sources/positive_rough_diagonal_reference.md)
adds the auxiliary diagonal
\(\mu=H+2H^2/c+c\) only on the rough sites and proves
\[
 \operatorname{Re}\mathcal A_+\ge(c/2)I,\qquad
 \operatorname{Re}\mathcal A_{D,+}\ge cI,\qquad
 \left|\frac{p_G}{p_+}\right|\le c^{-6N_D}.
\]
In these fermion formulas \(c=[27\pi^2L(L-1)]^{-1}\) is the
compression gap of the source note, distinct from the incoming
gauge comparison constant in Sections 1–2.
The complete coefficient cost is at most
\(\exp(12N_D\Lambda_{+,{\rm row}}B_+)\), with no exterior-volume
factor. The opposite quadratic remains exactly:
\[
 e^{-\lambda^TC\mathcal A\lambda/2}
 =
 e^{-\lambda^TC\mathcal A_+\lambda/2}
 e^{\mu\lambda_D^TC_D\lambda_D/2}.
\]
The resulting rough-root bound still requires a compact charge under
that same positive auxiliary scalar weight. Positivity alone does
not provide that probability estimate or the physical signed
normalizer.

## 4. Original current translation and terminal energy integration

[The stationary current calculation](step/curved_stationary_source_transport.md)
uses the actual first Wilson stationary Gaussian and the entire
physical source translation. It retains the conditional mean,
the mixed contact, the current-current contact and every induced
interaction term. Its centered current exponential has a uniform
energy reserve with its full integration footprint.

[The stationary-radius calculation](step/stationary_current_radius_obstruction.md)
exhibits a finite-width background for which
\[
 F_{12}^3(U_*)/g\ge(2t_c/119)g^{-1/4}.
\]
Thus a fixed pointwise source radius does not follow from the moving
good-field radius. This does not refute integrability under the
actual gauge law.

[The terminal energy theorem](terminal_curvature_energy.md)
supplies that integrability for the existing signed terminal
reference. In its original normalization,
\[
 \sum_{x,\mu<\nu}\|F_{\mu\nu}(x)\|_{\rm op}^2
 \le S_W(U)/2,\qquad
 \mathbb E_{S_j,g}e^{S_j/(2g^2)}\le s^{-d}.
\]
It bounds the complete current generating polynomial and all
21 curvature-pair source channels, including every complementary
Pfaffian and saturated source coefficient. Its interacting
extension uses an explicit energy-weighted test for the entire
actual remainder. That test has not been established for the
physical ultraviolet output, and the original fine-current
dictionary is not identified with a terminal-current dictionary.

The further
[stationary-current Gaussian theorem](scalar/stationary_current_weighted_gaussian.md)
uses the proved actual minimum to control the original fine current
at \(U_{*,j}\), before its complete fixed-radius Gaussian integration:
\[
 \sum_{x,\mu<\nu}\|F_{\mu\nu}(x;U_{*,j})\|_{\rm op}^2
 \le\frac{\mathcal S_j(U_{*,j};\bar U)}{2c}.
\]
Here \(c\) is the incoming gauge comparison constant of Section 1.
The original canonical field norm costs an explicit \(\sqrt{12}\)
per site-supported current row. Its complete marked exponential
therefore uses the energy constants \(144h_{\rm fine}^2/c\), or
\(288h_{\rm fine}^2/c\) with all 21 curvature-pair marks. A common
curvature-source radius \(c/28\) is admitted.

Keeping that entire exponential as an insertion lets the Gaussian
use only the original elementary-source shift and the already
admitted \(h_{\rm fine}\). All mixed and current-current contacts
and the entire interaction substitution remain exact. The bound
spends one quarter of the actual stationary scalar energy.
It is pointwise in the real coarse background and complete in the
source coefficients. It does not establish a fixed-radius absolute
coarse Taylor bound or a normalized interacting source ratio.
At \(j=0\) this is the microscopic Wilson current. At later canonical
depths the current of that step's fine input requires the full
inherited dictionary before it can represent the microscopic current.

## 5. Verification and separate AI reviews

The [verification manifest](verification_manifest.json) records every
file hash and the exact executed commands. The finite replays check
the following statements:

| Replay | Exact finite content |
| --- | --- |
| [Variational scalar words](verify_variational_scalar_comparison.py) | 324 averaging paths, six nine-plaquette panels, full noncommuting identities and incidence constants |
| [Global-minimum chart words](step/verify_global_minimum_chart_words.py) | All 324 original links, six/eighteen-face fillings and distinct periodic residues |
| [Actual second-step force](scalar/verify_actual_second_step_force.py) | Complete 18-coordinate quartic identity and 24 stationarity equations |
| [Curved current sources](step/verify_curved_source_transport.py) | Full source-shift signs, retained contacts, 144 Clifford trace pairs and finite-width arithmetic |
| [Rough Berezin attachment](sources/verify_berezin_attachment.py) | All coefficients of six exact full-source comparisons, including singular rough matrices |
| [Positive rough reference](sources/verify_positive_rough_reference.py) | Negative, zero and positive physical Pfaffians, exact compensation and all source coefficients |

Separate reviews cover the
[scalar force](reviews/scalar_force_energy_review.md),
[pair exponential](reviews/pair_reserve_centered_exponential_review.md),
[stationary sources](sources/curved_stationary_source_independent_review.md),
[terminal energy](reviews/terminal_curvature_energy_review.md),
[stationary-current Gaussian insertion](reviews/stationary_current_weighted_gaussian_review.md),
[global scalar comparison](reviews/variational_scalar_comparison_review.md),
[total-action chart](reviews/global_minimum_chart_review.md),
[good/rough attachment](reviews/collared_berezin_review.md), and
[positive rough reference](reviews/positive_rough_reference_review.md).
The stronger guarded-minimum result has its own
[separately attributed review](reviews/global_stationary_minimum_small_curvature_review.md).
Finite replays, analytic arguments and AI reviews retain their
different scopes; none is described as external refereeing.

## 6. Remaining requirements under the unchanged map

| Milestone | Actual remaining requirement | Credit from this packet |
| --- | --- | ---: |
| B08 | The interacting Ward-defined mass trajectory, with its actual locality and physical source domain | 0 |
| C14 | Complete original physical sources and composites, at their physical scaling, under the critically normalized interacting gauge law | 0 |
| C15 | The same actual step must admit every full output parameter, interaction, source weight and analytic radius as its next input | 0 |

The [refreshed input audit](sources/signed_source_input_audit.md)
records the precise scopes of concurrent signed-contact, critical
reference, nonlinear-history and finite Ward-root work. Issue 91
retains the broad mixed rough-history closure; its files are not
edited here. All preceding evidence, failed approaches, original
fields and source sectors are preserved.

The [independent criterion review](reviews/frozen_criterion_review.md)
checks these conclusions against every clause of the unchanged
B08, C14 and C15 acceptance statements.
