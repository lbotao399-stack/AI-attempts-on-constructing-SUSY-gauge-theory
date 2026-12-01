# Joint evolution of the complete density and its supersymmetry defect

Internal study for Li Botao by ChatGPT, GPT-6 Astra Pro, agent `locality_review`. Task: the joint C15/E07 continuation, with C14 source and mass-domain admission retained. Main input: `aac65b7e7e20d09d761487254c62fb962c06301c`. Historical comparison input: PR53 at `471f54bebc784dc7c628d3b9c1695455dbda6077`. Output scope: this study directory. No remote writes, new owner, score change, or completed physical iteration is claimed.

The first missing estimate is a bound on the complete Ward-marked activities in the **same** conditional gauge law, support weights, retained radius, source radii, and parameter domain as the ordinary interacting activities. The two bounds should be proved together. The exact algebra below identifies the quantity that can benefit from supersymmetry cancellation before absolute values are taken.

## 1. The useful exact mechanism

[Igarashi, Itoh and Sonoda, arXiv:0808.3430](https://arxiv.org/pdf/0808.3430), equations (2.18)–(2.29), transport a Ward operator as a complete composite insertion under the same integration as the Wilson action. Its evolution is linear in that insertion. The coarse symmetry transformation is itself a transported composite operator; retaining the original bare transformation instead would miss induced terms.

[Ellwanger, hep-th/9402077](https://arxiv.org/pdf/hep-th/9402077), equation (22), gives a homogeneous linear flow for the complete modified Slavnov–Taylor functional. Consequently an identity imposed at one scale persists under the exact flow. This supplies a cancellation mechanism, not a norm-contraction theorem.

The repository already has a classical vacuum-chart version in [`n1/joint_bv.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/471f54bebc784dc7c628d3b9c1695455dbda6077/n1/joint_bv.md). Its stationary classical transfer and locality do not establish the compact quantum estimate. Its explicit four-gluino exchange term also demonstrates why the complete interaction is required.

The constructive use of the identity is precise: calculate the complete gauge, gluino, Jacobian, normalizer, and source variation first; then estimate its sum. Estimating those terms separately can destroy the cancellation the identity provides.

## 2. An exact compact density identity without a Pfaffian quotient

Use the original Haar measure and the normalized contact Gaussian of the Wilson full-density theorem as the reference measure, denoted here by `nu`; `rho` is the full physical density relative to it, including every original source. The reference is only a representation of that density. It does not replace the physical action or signed normalization.

Let `delta` denote the complete local supersymmetry variation **including its Grassmann-odd spinor parameter**. Thus `delta` is an even derivation and the ordinary product rule applies. The parameter obeys the original boundary prescription. No constant global supersymmetry transformation on the thermal torus is assumed. Its reference-measure divergence is defined by integration by parts:

\[
\int \nu\,\delta F
=-\int\nu\,(\operatorname{div}_{\nu}\delta)F.
\]

The associated complete variation density is

\[
\delta\rho+(\operatorname{div}_{\nu}\delta)\rho.
\tag{1}
\]

It is defined even where a background Pfaffian or a scalar coefficient vanishes. Substituting the reference Gaussian into the divergence cancels the variation of that same Gaussian in the relative density. Equation (1) therefore retains exactly the original action variation, Haar/Berezin Jacobian, and source variations. Coefficients of the local parameter give the original local Ward insertions and contacts.

Write the complete normalized physical block as

\[
\rho_{\rm out}
=\int\nu_{\rm in}\,K\rho_{\rm in},
\qquad
\int\nu_{\rm out}\,K=1.
\tag{2}
\]

Both reference measures use their full original field spaces and orientations. For any chosen coarse variation `delta_out`, differentiation of (2), followed by fine integration by parts, gives exactly

\[
\begin{aligned}
&\delta_{\rm out}\rho_{\rm out}
 +(\operatorname{div}_{\nu_{\rm out}}\delta_{\rm out})\rho_{\rm out}\\
={}&\int\nu_{\rm in}\,K
 \left[\delta_{\rm in}\rho_{\rm in}
 +(\operatorname{div}_{\nu_{\rm in}}\delta_{\rm in})\rho_{\rm in}\right]\\
&+\int\nu_{\rm in}\,
 \left[\delta_{\rm out}K
 +(\operatorname{div}_{\nu_{\rm out}}\delta_{\rm out})K
 +\delta_{\rm in}K\right]\rho_{\rm in}.
\end{aligned}
\tag{3}
\]

To check the sign, the fine integration by parts identity is

\[
\int\nu_{\rm in}\,K
 \left[\delta_{\rm in}\rho_{\rm in}
 +(\operatorname{div}_{\nu_{\rm in}}\delta_{\rm in})\rho_{\rm in}\right]
=-\int\nu_{\rm in}\,(\delta_{\rm in}K)\rho_{\rm in}.
\]

There are two distinct objects. The first integral on the right of (3) is the inherited fine defect. The second is the exact mismatch between the chosen coarse variation and the complete normalized block. Neither may be identified with zero without its own argument. In a representation with a proved compatible deformed symmetry, the second integral is incorporated in that symmetry and its sources. Constructing a local representation with a controlled norm is part of the task.

This identity is finite-dimensional algebra and compact integration by parts. It imposes no nilpotency hypothesis on a Wilson-cutoff variation and assumes no exact cutoff supersymmetry.

## 3. An available full-density norm and its limitation

The existing [Wilson complete-density theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/471f54bebc784dc7c628d3b9c1695455dbda6077/n1/research/stage30_20261124/wilson/joint_density_norm.md), equations (1)–(6), sums every Grassmann degree and all source tags in a wedge-decomposition norm. Its exact conditional Gaussian gives

\[
\frac2{\sqrt3}+\frac1{\sqrt2}<\frac{39}{20}<2.
\tag{4}
\]

Consequently its complete physical block, in that relative-density representation at retained radius two, has operator norm at most one. The same established bound applies to a complete inherited defect density as an insertion. It applies also to the full source polynomial with a supersymmetry parameter tag. This is a direct corollary of the existing theorem, not a new physical mixing estimate.

An elementary joint norm is therefore the sum of the existing full-density norm and the existing norm of (1). In this norm the inherited part of (3) has the same block bound as the density itself; the last integral of (3) needs an additional bound. No division by the pointwise body is needed.

This does **not** close the renormalization group. The same source theorem explicitly pays an extensive envelope, whose per-coarse-cell coefficient changes by a factor 81. Its local activity statement also has an 81-fold anchor count and spends support exponent. The current [first-block budget](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/471f54bebc784dc7c628d3b9c1695455dbda6077/n1/research/october_ym_majorana_20261124/compact_whitening/budget.md) permits its support and analytic radii to decrease with the coupling. The stronger fixed next-input norms in [next_input_parameters.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/471f54bebc784dc7c628d3b9c1695455dbda6077/n1/research/october_ym_majorana_20261124/gauge_running/next_input_parameters.md) are not supplied by that corollary.

For local induction, the ordinary activities and their complete Ward variations must instead be priced in the existing [W5 complete coefficient and ordered-derivative norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md), with their full support unions. An inherited density estimate and this conditional activity estimate are different mathematical statements.

## 4. Normalizers and coincident contacts must evolve with the defect

For the actual gauge kernel in the compact first-block proof, retain its `q`, `t`, and Haar function `Z`:

\[
K=\frac{\exp(4q/g^2)}{Z(4t/g^2)}.
\]

At fixed `g`, its exact variation is

\[
\delta K
=\frac4{g^2}K
 \left[\delta q-\frac{Z'(4t/g^2)}{Z(4t/g^2)}\delta t\right].
\tag{5}
\]

The second term is required in (3). For a variation of incoming arguments with a fixed outgoing reference, normalization gives

\[
\int\nu_{\rm out}\,\delta_{\rm in}K=0.
\]

For a variation of outgoing fields, the integration by parts identity instead gives

\[
\int\nu_{\rm out}
\left[\delta_{\rm out}K+
(\operatorname{div}_{\nu_{\rm out}}\delta_{\rm out})K\right]=0.
\]

Neither identity gives a zero expectation in the different incoming conditional law at fixed outgoing field. This distinction prevents a false pointwise or conditional smallness claim.

For any complete insertion density `F`, differentiation of the same block gives

\[
\begin{aligned}
\partial_m\int K F
&=\int\big[(\partial_m K)F+K\partial_m F\big],\\
\partial_\beta\partial_m\int K F
&=\int\big[(\partial_\beta\partial_m K)F
 +(\partial_m K)\partial_\beta F
 +(\partial_\beta K)\partial_m F
 +K\partial_\beta\partial_m F\big].
\end{aligned}
\tag{6}
\]

Parameter-dependent reference measures add their exact density derivatives to the same kernel. Freezing them would change the derivative. PR158 already gives the original mass/gauge insertion identities and the cubic coupling contact; equation (6) must reproduce those identities after full integration.

The normalized physical partition is unchanged by a normalized block:

\[
\int\nu_{\rm out}\rho_{\rm out}
=\int\nu_{\rm in}\rho_{\rm in}=Z_m.
\tag{7}
\]

Thus the same signed `Z_m` normalizes both the density and each complete defect insertion at every depth. Parameter derivatives retain the corresponding derivatives of `Z_m`. Its invariance removes artificial repeated scalar normalization factors; it does not bound the physical reciprocal `1/Z_m` or any conditional reciprocal.

[Pagani and Sonoda, arXiv:1707.09138](https://arxiv.org/pdf/1707.09138), equations (15), (22), and (79)–(83), show why a product of separately transported composite operators is generally not the transported product: additional local contact operators are required. Here those contacts are retained directly by evolving the complete source polynomial and its marked coefficients.

## 5. Exact numerical reserve for a prospective defect induction

Suppose the separately proved marked connected estimate is

\[
\frac{\epsilon}{(1-q)^2},\qquad 0\le q<1,
\tag{8}
\]

where `epsilon` is the complete Ward-mark price and `q` is the same cluster ratio as for the ordinary activities. This is a conditional activity interface. It does not assert that the actual conditional gauge law supplies either price.

Suppose further that a full rescaling and counterterm-matching theorem gives a factor `1/3` on the remaining defect, while retaining all of its fields and sources. Then the step multiplier is

\[
\frac1{3(1-q)^2}.
\tag{9}
\]

The reserve `q<=1/2` gives an upper bound `4/3`, which does not close a contracting induction. The stricter reserve `q<=1/4` gives exactly

\[
\frac1{3(1-1/4)^2}=\frac{16}{27}<1,
\qquad
\sum_{j=0}^{\infty}\left(\frac{16}{27}\right)^j
=\frac{27}{11}.
\tag{10}
\]

An additive error introduced after each such step is therefore amplified by at most `27/11` when its stepwise bound is uniform. Vanishing restoration still requires those additive errors and the initial defect to vanish in the target limit.

The factor `1/3` is a substantive missing hypothesis. Engineering dimension alone does not prove it for the full Wilson defect. Mass mixing, current mixing, local contacts, and the complete field/source transformation must be matched on the actual trajectory before that inequality can be used. With a different proved rescaling multiplier, equation (9) must use that multiplier.

## 6. What the symmetry can constrain

The homogeneous transport identity means that a symmetry-consistent interaction does not create an independent arbitrary breaking coefficient at every scale. The complete generated action and generated symmetry/source maps satisfy coupled equations. Relevant or marginal coefficients can be solved subject to these equations while the complete remainder is retained; the equations do not license deleting that remainder.

There are already concrete cancellations in the repository. [full_clover_ward_force.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/471f54bebc784dc7c628d3b9c1695455dbda6077/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_clover_ward_force.md) converts the full force insertion divided by `g` into an actual cubic gluino insertion with coefficient `g/4`, using Haar integration by parts. It also proves that the lattice Bianchi defect has zero linear term. Those results identify favorable complete combinations. Their signed thermal insertion bounds do not by themselves give W5's conditional support and derivative prices.

The continuum algebraic result of [Maggiore, Piguet and Wolf, hep-th/9507045](https://arxiv.org/pdf/hep-th/9507045) identifies allowed counterterms through one generalized symmetry identity. Its erratum explicitly permits independent gauge-field and gluino wave-function renormalizations in Wess–Zumino gauge. Equal raw gauge and gluino anomalous dimensions are therefore not an admissible substitute for the needed coupled estimate. The repository's classical master-action note already preserves this qualification.

For the Wilson route, no new assertion that only one finite-cutoff coefficient remains free is made here. Such a statement requires the actual transported Ward identities on the full output and a quantitative solution of their coefficient relations. The physical mass condition, the scalar reference/coercivity, and the next spectral/source domain remain part of the same induction.

## 7. The next constructive deliverable

Prove, on one identical admitted input domain:

1. The exact full-activity representation of the conditional gauge integral, with the ordinary W5 price.
2. The complete variation of that representation, including every term of (3), (5), and (6), with the Ward-mark price in the same norm.
3. The actual coefficient-matching and rescaling inequality used after the marked connected bound, including the relevant mass direction and all current/source contacts.
4. Preservation of the fixed support exponent, retained/source radii, normalized physical source dictionary, and next-step inverse/coercivity bounds.

The useful advance is the joint interface: exact symmetry cancellations are preserved before the same connected estimates are applied to the density and its defect. A physical closure theorem still requires those four suppliers.
