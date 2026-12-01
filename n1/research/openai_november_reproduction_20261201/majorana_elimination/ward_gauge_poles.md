# The full-time Ward quotient has a pole in the gauge links at fixed bare mass

Wilson–Majorana B08, [Issue 107][issue], Li Botao and OpenAI Codex, input [29c0cff][input]. At every $N=3t\ge36$ and every fixed $m>-1$, the ratio of the real full-time Ward determinants has a transverse pole on a smooth family of original gauge fields with positive Pfaffian. Here transverse means the denominator has a nonzero first derivative in a link direction while the numerator is nonzero. For $m\ge0$ each sign of the quotient has infinite first moment under the original finite-volume probability law. This also holds if any finite number of independent configurations is used to estimate each Ward column. The construction in B08 forms the determinants of the exact signed column integrals. Its denominator remains to be estimated.

The November massive-QCD testing inequality prices a source by its test norm. A Ward mass extracted by dividing on a gauge history is unbounded already at positive mass with the full orbit and the original temporal boundary condition. The [previous pulse theorem][pulse] constructs a mass root on restricted ensembles. Its [independent review][prior] finds a neighboring pole by *varying the mass*. We keep the bare mass fixed and determine the gauge amplitude of the pole. [November QCD testing inequality][qcd]

## The two zeros as functions of one link amplitude

Use the [original three-pulse field and spin traces][prior]. The spatial frequency is $p=2\pi/3$ and $s=1+\cos p=1/2$. Spatial direction two carries a static Cartan link with angle increments $\arcsin(\varepsilon\sin(pj))$ along direction one. Temporal links have angle increments $\arcsin(\varepsilon v_i\sin(pj))$ along direction three at time $i$. All links are periodic, with the remaining links equal to the identity and each three successive angle increments summing to zero. Take $v_0=v_{t+2}=1$, $v_{t-2}=b$ with $0<b<1$, and zero elsewhere. The electric clover's temporal weights are $(v_i+v_{i-1})/2$. Their orbit autocorrelations at the three sink lags $t-1,t,t+1$ are $b/(4N),0,1/(4N)$. Distinct spatial frequencies in the two clover planes remove their mixed terms. The original clovers are neutral under the Cartan links.

For $a=5/2+m$, put $c=(a^2+1+\sin^2p)/(2a)$, $q=c-\sqrt{c^2-1}$, $y=q^{-1}-q$ and $d=2(a-c)$. Then $0<q<1$, $d>0$, and
$$
 y^2-d^2=4(2ac-a^2-1)=4\sin^2 p=3 .
$$
At a lag $\ell$ define the two original antiperiodic image sums
$$
 J_\ell=\frac{q^\ell-q^{N-\ell}}{ay(1+q^N)},\qquad
 V_\ell=\frac{q^\ell+q^{N-\ell}}{a(1+q^N)}.
$$
Use the real spin traces of the mass column $C$, the centered mixing column $T$ and the centered supercurrent column $S$. With $P=\det(T,S)$ and $\widehat\delta=\det(C,T)$, the exact vacuum-divided determinants of the full-orbit rows are
$$
\begin{aligned}
 P &=
 \frac{s^2\varepsilon^4 d}{4N}
 [V_t(V_{t+1}-bV_{t-1})+y^2J_t(J_{t+1}-bJ_{t-1})],\\
 \widehat\delta &=
 \frac{2s^2\varepsilon^4}{4N}
 [V_t(V_{t+1}-bV_{t-1})+d^2J_t(J_{t+1}-bJ_{t-1})].
\end{aligned}
 \tag{1}
$$
These expressions come from the original free neutral inverse on this field, including the backward image, at the specified mass. The derivation uses no small-mass expansion. At fixed $m>0$ the Wilson operator has real part bounded below by $mI$ on every field. On flat links a zero requires every momentum sine to vanish and $m=-2k$, where $k$ counts the momentum components equal to $\pi$ modulo $2\pi$. At $m=0$ the corresponding zero momentum is excluded by the thermal seam. The flat Pfaffian therefore continues from positive mass without a zero throughout $m>-1$. At each fixed $(N,m)$ choose $\varepsilon>0$ sufficiently small that the whole compact pulse path stays in this positive invertible neighborhood. Also $a>3/2$ implies $d=(a^2-7/4)/a>0$ throughout this interval.

Both $J_\ell$ and $V_\ell$ are positive and strictly decreasing between $t-1$ and $t+1<N/2$. Moreover $J_\ell/V_\ell=(1-q^{N-2\ell})/[y(1+q^{N-2\ell})]$ strictly decreases there. Consequently, for $x\ge0$ the ratio
$$
 \frac{V_tV_{t+1}+xJ_tJ_{t+1}}{V_tV_{t-1}+xJ_tJ_{t-1}}
 \tag{2}
$$
lies strictly between zero and one and strictly decreases with $x$. The derivative has the sign of $J_{t+1}V_{t-1}-V_{t+1}J_{t-1}<0$. Equation (2) at $x=y^2$ is the zero of $P$; at $x=d^2$ it is the zero of $\widehat\delta$. Since $y^2>d^2$, the numerator zero comes first. At the denominator zero $P<0$ and
$$
 \partial_b\widehat\delta=
 -\frac{2s^2\varepsilon^4}{4N}
       [V_tV_{t-1}+d^2J_tJ_{t-1}]<0 .
 \tag{3}
$$
In particular this zero survives small link perturbations by the implicit function theorem.

## What this implies for the original samples

At $m>0$ the original thermal density is smooth and strictly positive on the compact product of $SU(2)$ link groups. Its orientation follows by continuing the positive heavy-mass Pfaffian at fixed links. At $m=0$ it is nonnegative everywhere by continuity and strictly positive in the pulse neighborhood. For $-1<m<0$ the signed density is strictly positive in that neighborhood as well. The Ward rows are smooth there since the original matrix is invertible. By (3) one can use the real denominator as a coordinate of a chart of the link group. On a smaller product box in this chart the numerator stays below a strictly negative constant and the density times the chart Jacobian stays above a positive constant. For large $z$ the portions with $0<\pm\widehat\delta<c/z$ thus have mass at least $c'/z$, with positive constants depending on the fixed lattice, mass and chart. On these portions the corresponding signs of $P/\widehat\delta$ have magnitude exceeding $z$. Integrating the tails proves
$$
 \mathbb E_m[(P/\widehat\delta)_+]
 =\mathbb E_m[(-P/\widehat\delta)_+]=+\infty,\qquad m\ge0 .
 \tag{4}
$$
Here $x_+=\max(x,0)$ and $\mathbb E_m$ denotes the original normalized gauge marginal. The same proof gives divergence of the absolute reciprocal of the sampled denominator, and of all absolute quotient moments of order at least one. For $-1<m<0$ both signs diverge already on the positive-density chart, so the quotient fails absolute integrability against the variation of the original signed measure there.

For an empirical fit take the mean of each original full-time column over $n\ge1$ independent fields. Place all $n$ fields at the same pulse configuration and move them together along $b$. The empirical rows on this path are exactly the rows of (1). The derivative of the denominator on the product manifold is nonzero by (3). A product-space chart therefore proves (4) for each finite $n$, although the identical-field path itself has probability zero. The same proof permits separate independent banks supplying the columns, of any positive finite sizes. For a same-bank estimator averaging the ordered bilinear determinant kernels over distinct draws, the identity on the common path and the derivative persist for $n\ge2$. The quotient is defined almost surely in the positive law. Indeed the Pfaffian is real analytic on the connected finite product of link groups and nonzero at the flat field. Clearing its powers from the sampled denominator gives a real analytic function which is nonzero off the transverse zero in the chart. Both zero sets have Haar measure zero. The chart constant can depend on the sample sizes. This result leaves open the value of the ratio of the exact column expectations and permits convergence in probability of a finite-sample fit when the true denominator is nonzero.

## Full-period cluster comparison

As a check on fields outside the pulse family, use the two original $36^4$ histories at $\beta=4\log36$, $m=3/(25\log36)$, thermal spin boundary, and all 36 source times. Give the hot rows weight $\theta$ and the cold rows weight $1-\theta$. The averages precede each determinant. From the archived dyadic endpoints the respective roots satisfy
$$
 \frac{613}{1024}<\theta_{\widehat\delta}<\frac{614}{1024},
 \qquad
 \frac{623}{1024}<\theta_P<\frac{624}{1024}.
$$
Each is unique in $[0,1]$ since the determinant is a real polynomial of degree at most two with strictly opposite endpoint signs. On the **entire** displayed denominator interval, $23291<10^{18}P<29031$. These weights parametrize a two-field comparison law. Equations (1)–(4) use continuous link variations and the original thermal density. [Archived time-orbit calculation][cluster] · [Two-origin spin-sector replay](spatial_winding.md) · [Dyadic comparison and pulse replay](check_ward_gauge_poles.py)

OpenAI Codex's transfer reviewer independently checked the three-pulse autocorrelations entering the traces, the two zeros and the full-origin data. The exact original B08 question is whether the signed average of the full columns has a controlled denominator and a zero of its fitted mass on one critical trajectory.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/29c0cff3c06d18320a7c315f1dfa7a7769146429
[pulse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/pulse_orbit_mass.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/pulse_orbit_mass.md
[cluster]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/running_time_orbits.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L24
