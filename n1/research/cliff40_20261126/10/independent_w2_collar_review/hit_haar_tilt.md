# SU(2) Haar cap and a finite pure-Wilson comparison

This is a check in two explicit benchmark measures, **not** identification of either with the physical W5 marked conditional law. The curvature event is the elementary fine plaquette defect \(\|\operatorname{Ad}(U_p)-I\|_{\rm op}>\delta\), with current \(\delta=2.668113\times10^{-7}\) (the \(q\le0.90\) bare-collar cutoff) and the earlier \(8\times10^{-10}\) for comparison, using the real adjoint representation with its Euclidean operator norm.

## Exact independent-link Haar benchmark

Write an SU(2) element as \(\cos\theta+i\sin\theta\,\mathbf n\cdot\sigma\); Haar \(\theta\in[0,\pi]\) has density \((2/\pi)\sin^2\theta\). The adjoint rotates by \(2\theta\), so the defect is \(2\sin\theta\). Both central neighborhoods, around \(+I\) and \(-I\), count as good; ignoring the second undercounts goodness by a factor of two. Put \(x=\delta/2\), \(a=\arcsin x\). The exact Haar good mass is
\[
 g=\frac{2a-\sin(2a)}{\pi}
  =\frac4\pi\int_0^x\frac{t^2\,dt}{\sqrt{1-t^2}},
 \quad \frac{4x^3}{3\pi}\le g\le \frac{4x^3}{3\pi\sqrt{1-x^2}}.
\]
The current larger cap still has \(g\approx1.0076542329\times10^{-21}\).

| Adjoint cap | Haar good mass \(g\) | Required density upper bound \(M\), at least | Pure Wilson necessary \(\beta\) from the conditional upper bound below |
| --- | ---: | ---: | ---: |
| \(2.668113\times10^{-7}\), current | \(1.00765423\times10^{-21}\) | \(9.92403909\times10^{20}\) | \(2.31502477\times10^{12}\) |
| \(8\times10^{-10}\), earlier | \(2.71624436\times10^{-29}\) | \(3.68155389\times10^{28}\) | \(2.57504075\times10^{17}\) |

Independent Haar link variables make each plaquette holonomy Haar (translation/inversion invariance), and holonomies with disjoint link sets independent (measurable functions of disjoint independent variables). For a disjoint witness list of size \(k\), the probability all are bad is exactly \((1-g)^k\). This product input is rigorous but the parameter is essentially one, not remotely the sufficient \(p_*\approx3.104\times10^{-45}\) in [the six-color criterion](hit_plaquette_edge_color.md).

For a normalized volume law \(\mu=f\mu_0\) dominated by product Haar, \(f\le M\) gives \(\mu(\mathrm{good})\le Mg\). To allow even the singleton bound \(\mu(\mathrm{bad})\le p_*\), one needs \(M\ge(1-p_*)/g\approx9.92404\times10^{20}\) at the current cap (earlier \(3.68155\times10^{28}\)). A looser \(M\) does not establish small badness; it just fails to rule it out. If the comparison instead supplies \(f\ge m\), then \(\mu(\mathrm{bad})\ge m(1-g)\), requiring \(m\lesssim3.104\times10^{-45}\). No volume-uniform product-tail inference follows by merely multiplying one-plaquette comparisons.

## A normalized finite pure-Wilson nearest-link subcase

Use a finite ordinary hypercubic pure-gauge Wilson measure with normalized density proportional to \(\exp[(\beta/2)\sum_p\operatorname{Re}\operatorname{tr}U_p]\), \(\beta\ge0\), no fermionic weight or additional constraints and no degenerate wrapped plaquettes. Condition on all links except one belonging to the witness. The affected action terms are the at-most-six staples. In quaternion coordinates each term is a linear form with unit vector coefficient, so Haar conditional density is
\[
 f_s(U)=\frac{e^{s\cos\theta'}}{Z(s)},\qquad
 0\le s\le6\beta,\qquad
 Z(s)=\int_0^\pi e^{s\cos t}\frac2\pi\sin^2t\,dt .
\]
Here \(\theta'\) is measured relative to the staple sum axis. The good cap is in a possibly different orientation, but its Haar volume is still \(g\) since the other three witness links are fixed. We do not assume staple and curvature cap alignment.

For \(0\le t\le R=1/\sqrt{\max(1,s)}\), \(\sin t\ge2t/\pi\) and \(\cos t\ge1-t^2/2\). Integrating only this interval gives
\[
 Z(s)\ge e^{s-1/2}\frac{8 R^3}{3\pi^3},
 \qquad
 \sup_U f_s(U)\le C\,\max(1,s)^{3/2},\quad C=3\pi^3e^{1/2}/8<20 .
\]
The upper bound \(C<20\) follows, for example, from \(\pi<22/7\) and \(e^{1/2}<5/3\). Therefore every pure-Wilson conditional good probability is at most \(\min(1,gC\max(1,6\beta)^{3/2})\). For the current cap and \(\beta\le10^{12}\), this is uniformly below 0.33 by the coarse rational check \(g<1.1\times10^{-21}\). For the earlier cap and \(\beta\le2\times10^{17}\), it is below 0.8 using \(g<3\times10^{-29}\). The displayed necessary \(\beta\) values are the points where this conditional good probability upper bound first allows \(1-p_*\). This is a deliberately modest **necessary** statement in the displayed convention, not a sufficient large-\(\beta\) estimate. Even the one-point probability is much larger than the target at any lower such \(\beta\). For a disjoint list, one may also iterate the uniform *lower* bad bound by conditioning off a single designated link of each witness in turn: other witness events do not read that link. This use of conditional bounds requires no pure-Wilson independence.

The real W5 law includes the actual coarse likelihood, likelihood denominator, conditional prediction/mark rules and physical Pfaffian. Its one-link density need not be this Wilson staple law or bounded-comparable at the required scale. No estimate is claimed there. The result argues that the perturbative bare collar cap by itself does not naturally define a rare-bad event in these benchmark measures.

Reproduce: `python3 hit_haar_tilt.py`. The small-cap numerical display avoids cancellation by the positive integrand series; simple analytic bounds and coarse rational checks justify the obstruction quoted here.
