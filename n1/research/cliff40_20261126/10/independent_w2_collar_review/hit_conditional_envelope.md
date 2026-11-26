# Deciding the conditional one-link route before paying a bad cluster

**Scope.** The exact law formula is read from [pinned W5 \(a9013875\), Eqs. (1), (3), (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L11-L85). Positive density/normalization and coarse-response bounds do not give a fine-link probability tail. The all-exteriors no-go below concerns pure Wilson, not the actual W5 law.

## A minimal sequential condition and a stronger local sufficient envelope

Let \(A_i\) be bad curvature on read-disjoint elementary witnesses. From the chain rule, to obtain \(\Pr(\cap_{i=1}^k A_i)\le p^k\) it suffices that each conditional factor \(\Pr(A_i\mid A_1\cap\cdots\cap A_{i-1})\le p\), omitting zero-probability prefixes. There is no reason to prove uniformity under all arbitrary exterior fields if one can instead prove this estimate on the revealed-bad histories. For a one-link method choose one link \(e_i\) within each witness. The previous events do not read \(e_i\). A uniform update-kernel bound \(\nu(A_i\mid U_{\ne e_i})\le p\) therefore implies the sequential bound by the tower property, automatically preserving the actual normalization. More flexibly, if this update bad probability is at most \(q\) outside an exterior exceptional set \(E_i\), it is enough to prove
\[
  \Pr(E_i\mid A_1\cap\cdots\cap A_{i-1})\le\varepsilon,\qquad
  q+(1-q)\varepsilon\le p.
\]
An unconditional exception probability cannot just be substituted for \(\varepsilon\). For example, a bad witness can reveal precisely the same rare obstruction that another witness requires. No Dobrushin interdependence estimate is supplied: a total variation perturbation bound from a reference one-link conditional with bad mass \(q_0\) would suffice if the perturbation is at most \(p-q_0\) on the admissible exteriors. Dobrushin small influence by itself does not establish one-point concentration, as independent Haar (zero influence and near-unit bad mass) shows.

At a fixed exterior the one designated link is Haar prior, and its cap-good set \(G\) has Haar mass \(g\) as in [Haar/Wilson cap comparison](hit_haar_tilt.md). For the conditional unnormalized weight \(f\) the exact required odds are
\[
 \frac{\int_{G^c}f\,dH}{\int_G f\,dH}\le\frac{p}{1-p}.
\]
A two-zone pointwise sufficient comparison is \(f|_G\ge m_{\rm good}>0\), \(f|_{G^c}\le M_{\rm bad}\) and \(M_{\rm bad}/m_{\rm good}\le p g/((1-p)(1-g))\). It is sharp as a certificate using just these two bounds: a constant on each zone gives equality. Conversely, if \(f\) has finite essential log-oscillation \(D\), its odds are at least \(e^{-D}(1-g)/g\). Thus a *necessary* log-oscillation for such small badness is \(D\ge\log[(1-p)(1-g)/(p g)]\); large oscillation itself does not suffice as it may favor the bad region. At current radius \(2.668113\times10^{-7}\), \(g\simeq1.00765\times10^{-21}\) and at the six-color sufficient \(p\simeq3.104\times10^{-45}\), the two-zone ratio is about \(3.128\times10^{-66}\) and the necessary log-oscillation is about 150.8303. For the earlier \(8\times10^{-10}\) cap they are \(8.431\times10^{-74}\) and 168.2594.

## What the pinned normalized law actually supplies

Fix a real coarse field \(V\) and all fine links except \(e\). Write \(\tilde U(u)\) for that configuration with \(U_e=u\), and \(b(U)=\rho_k(U)f_k(U)\). From (1) and (3), the fine-link Gibbs weight *after marginalizing choices* is exactly
\[
 f(u)=b(\tilde U(u))
 \sum_t \mathrm{likelihood}(\tilde U(u),t)
       \mathrm{noise}_{\beta}(\mathrm{prediction}(\tilde U(u),t),V).
\]
Normalize over the *one link* for the conditional. The global coarse denominator cancels here, but the incoming body, tag likelihoods and prediction retain their dependence on \(u\). Conditioning on an explicit tag instead would keep the tag-specific weight and cannot be substituted without a bound on that joint conditional. The proof in the pinned text estimates changes in coarse \(V\) with \(U\) fixed, and explicitly does not assume spatial mixing (lines 65–71). It supplies neither the target good-set preference nor the required exception rate when fine \(u\) varies. At finite volume the bounded price and normalized tags bound \(K(U,V)\) between \(Z^{-m}e^{-2\beta\,\mathrm{penalty}\,m}\) and \(Z^{-m}\), where \(m\) is the number of coarse bonds, but this is a full-volume crude comparison and does not favor the particular good cap. It gives no influence bound for the incoming body. In fact at fixed \(V_0\) the abstract positivity/integrability hypotheses alone even allow taking a mathematical test body \(b(U)=1/K(U,V_0)\), giving Haar exactly at \(V_0\). This is a logical countermodel to obtaining a tail from those hypotheses alone, **not** a proposed replacement of the physical body.

## Pure Wilson: no uniform all-exteriors strategy at any finite \(\beta\)

For the finite pure-Wilson normalization of the comparison note, the conditional link density is a staple tilt with \(s=\beta\|\sum \text{six staple quaternions}\|\). On the unwrapped hypercubic stencil, choose the six middle links parallel to \(e\) independently, three central \(+I\) and three central \(-I\); set the perpendicular staple links to \(I\). These six length-three staple paths have no shared links and do not read \(e\). Their quaternion sum vanishes exactly, hence the conditional link is Haar, whatever finite \(\beta\). The exterior distribution at finite \(\beta\) has full support, and the good conditional mass is continuous along exteriors tending to this fixture (uniform convergence of the conditional density to Haar suffices). Therefore the **essential supremum** of one-link conditional bad mass is at least \(1-g\), even though precisely balanced staples might have probability zero. This rules out an all-exteriors one-link bound at the target \(p\) for every finite \(\beta\) in this benchmark. It does not rule out good unconditional \(\beta\to\infty\) behavior or a rare-exterior proof under the weaker sequential exception condition above. Geometry with degenerate wrapped staples or constraints requires a separate check and is not used.

Reproduce with `python3 hit_conditional_envelope.py`: checks the exact center-valued staple cancellation on 18 distinct fine links and the numerical conditional thresholds. No estimate of these exceptional exteriors under the actual W5 marked law has been proved.
