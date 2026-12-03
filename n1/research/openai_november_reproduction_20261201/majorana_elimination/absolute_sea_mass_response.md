# Moving the sea mass through regular Wilson Pfaffian zeros

Wilson–Majorana B08/C14, [Issue 107][issue], input [fbbc584b][input]. Li Botao, human operator. OpenAI Codex calculation. The November QCD declaration `Calibration.Transported` starts each physical mark in the density of its own run. The November chiral `Metered.unit` uses a normalized functional. Here changing the sea mass changes that density and its normalization. [QCD, lines 158–171][qcd] · [SU(5), lines 22–29][chiral]

Fix $N=3t\ge36$ and finite $\beta>0$, including $\beta=4\log N$. Use product fundamental Haar probability $dU$, Wilson plaquette energy $E$ and the original temporal antiperiodicity. Write $p_m(U)$ for the oriented Pfaffian at bare mass $m$, $Z_{\rm abs}(m)=\int |p_m|e^{-\beta E}dU$, and $\nu_m$ for the corresponding probability. The signed vacuum uses $p_m$ in this integral. Define the affinity of two absolute sea laws by
$$
 \mathcal A(m,m+h)=
 \int\frac{\sqrt{|p_m p_{m+h}|}}{\sqrt{Z_{\rm abs}(m)Z_{\rm abs}(m+h)}}e^{-\beta E}\,dU .
$$
The Pfaffian is real analytic in the links and monic of degree $6N^4$ in the bare mass in the charge normalization. The flat thermal field has nonzero Pfaffian for all real $m>-1$. Thus at each such fixed mass the zero set has Haar measure zero and $Z_{\rm abs}>0$.

**Pointwise loss.** At every $-1/2\le m<0$ the [two-layer Wilson crossing](absolute_sea_mass_crossing.md) has both nonzero mass derivative and nonzero gauge derivative of $p_m$, as used in the [valence-derivative proof](reflected_running_mass_cost.md). Use the gauge coordinate $x=p_m$ and a compact box of transverse coordinates. On a smaller box the smooth positive Haar–Wilson density is bounded below, and $\partial_m p_m$ has constant sign with modulus bounded below for all sufficiently small mass shifts. Write $B$ for a common upper bound there on $|\partial_m p|$. The two Pfaffians are positive on $2B|h|<x<a$ for a small fixed $a>0$. Here $|p_{m+h}-x|\ge c|h|$. The normalizers are Lipschitz and bounded below on a compact mass neighborhood by positivity and uniform bounds on the polynomial derivative. Shrinking $a$ keeps the change of the normalizer times $x$ below half the last lower bound in common units. The two normalized densities relative to $e^{-\beta E}dU$ differ by at least $c'|h|$, and the square of the sum of their square roots is at most $C x$. Their squared square-root difference is therefore at least $c''h^2/x$. Integration gives, with constants depending on $m,N,\beta$,
$$
 \liminf_{h\to0}\frac{1-\mathcal A(m,m+h)}{h^2\log(1/|h|)}>0.                 \tag{1}
$$
In particular the square-root density has no square-integrable mass derivative at these masses. The same box gives infinite second moment for the centered logarithmic mass derivative, whose singular part is $(\partial_m p_m)/p_m$. The derivative of the absolute normalizer exists by dominated convergence away from the Haar-null zero set. A differentiable adjustment of the common Wilson stiffness on a finite lattice adds a bounded energy term to the logarithmic derivative and preserves this obstruction. The [direct mass-pair calculation](absolute_sea_mass_crossing.md) also treats finite mass changes.

**The coefficient on the full gauge integral.** Let $\varphi$ be a real continuous function supported in a compact subinterval of $(-1,\infty)$. In the following sum $r$ runs over the *simple real mass roots* of the polynomial $p_\bullet(U)$ for that same gauge field; roots outside the support contribute zero. With $\partial_r p_r$ the bare-mass derivative at fixed $U$,
$$
 \lim_{h\to0}\int\varphi(m)
 \frac{1-\mathcal A(m,m+h)}{h^2\log(1/|h|)}\,dm
 =\frac14\int e^{-\beta E}
 \sum_{r\;{\rm simple\ mass\ roots}}\frac{\varphi(r)|\partial_r p_r(U)|}{Z_{\rm abs}(r)}
 \,dU .                                                                     \tag{2}
$$
The right side integrates only over roots in the mass domain of $\varphi$. Both signs of $h$ give the same limit.

To prove (2), hold $U$ fixed first. In a neighborhood of a simple root $r$, subtract $\sqrt{|\partial_r p_r|}\sqrt{|m-r|}$ from $\sqrt{|p_m|}$. The remainder is $O(|m-r|^{3/2})$ with derivative $O(|m-r|^{1/2})$. At a root of multiplicity $k\ge2$ the original square root itself has square-integrable derivative since it is $|m-r|^{k/2}$ times a smooth nonvanishing factor. Outside all root neighborhoods it is smooth. The integral of the squared translation difference of any of these regular pieces is $O(h^2)$ by Cauchy–Schwarz. For the simple-root model on either side, at distance $x>2|h|$ the squared difference equals $h^2/(4x)+O(|h|^3/x^2)$. The region $x\le2|h|$ contributes $O(h^2)$. The two sides together give $|\partial_r p_r|/2$ times $\varphi(r)$ in the limit for the *squared difference*. Continuous weights follow by shrinking the root neighborhoods. Cross terms with the regular pieces vanish after the same scaling.

For a bound independent of $U$, on a compact neighborhood of the mass support put $M\ge\max(1,|p_m|,|\partial_m p_m|)$. The function $q=|p_m|$ has at most $2\deg p_m+1$ monotone intervals. On each such interval the squared derivative integral of $\sqrt{\max(q,M|h|)}$ is at most $M\log(1/|h|)/4$, by integrating $|q'|/q$ over the part above the threshold. The difference between the unclipped square root and this function has oscillation at most $\sqrt{M|h|}$ and total variation at most $(2\deg p_m+1)\sqrt{M|h|}$. Its squared translation difference integrates to at most $(2\deg p_m+1)Mh^2$, by the total variation translation bound. This supplies dominated convergence in the gauge integral. For normalization, the integral of the squared difference of the **unnormalized** square roots equals
$$
 2\sqrt{Z_{\rm abs}(m)Z_{\rm abs}(m+h)}\, [1-\mathcal A(m,m+h)]
 +[\sqrt{Z_{\rm abs}(m+h)}-\sqrt{Z_{\rm abs}(m)}]^2 .
$$
The last term is uniformly $O(h^2)$. The reciprocal prefactor converges uniformly on the mass support. This yields the factor $1/4$ in (2).

On the same mass domain the distributional second derivative of $Z_{\rm abs}$ is
$$
 Z_{\rm abs}''=
 \left(\int e^{-\beta E}\operatorname{sgn}(p_m)\partial_m^2p_m\,dU\right)dm
 +2\int e^{-\beta E}\sum_{r\;{\rm simple\ mass\ roots}}
           |\partial_r p_r(U)|\,\delta_r\,dU .                               \tag{3}
$$
Here $\delta_r$ is the unit point mass at $r$. For a fixed polynomial only its simple real roots give jumps of the first derivative of its absolute value. Degree and derivative bounds justify integration of that identity. The last measure in (3) is absolutely continuous in mass: on each simple-root chart $r=r(U)$ is real analytic. A constant value on a nonempty open gauge set would force the Pfaffian at that mass to vanish identically, in conflict with the flat thermal field. On a connected chart at least one gauge partial derivative of $r$ is therefore nonzero almost everywhere. A countable cover by charts where this derivative is nonzero and change of variables give absolute continuity. The excluded critical points have Haar measure zero. In particular the first derivative of $Z_{\rm abs}$ is locally absolutely continuous. At each of the negative masses of (1), a smaller transverse chart gives a strictly positive local lower bound on the density of the crossing measure; a finite covering works on compact negative subintervals within that range. Equation (2) also holds for interval indicators with endpoints in the mass domain, since its limiting measure has no atoms. It does not assert pointwise equality in (1).

**Two bounded measurements.** On one absolute-law draw at $m$ record whether the signs at $m$ and $m+h$ differ. The probability of either Pfaffian vanishing at either fixed mass is zero. At a simple root a segment of mass length $|h|$ switches sign, and the integral of $|p_m|$ on that segment divided by $h^2$ tends to $|\partial_r p_r|/2$. Higher roots contribute zero to this limit. At fixed field and sufficiently small $h$ the intervals of distinct roots are disjoint. For arbitrary $h$ the sign event is contained in at most $\deg p_m$ such intervals, where $|p_m|\le M|h|$. Dominated convergence gives exactly
$$
 \lim_{h\to0}\int\varphi(m)
 \frac{\Pr_{\nu_m}[\operatorname{sgn}p_m\ne\operatorname{sgn}p_{m+h}]}{h^2}\,dm
 =\frac12\int e^{-\beta E}\sum_{r\;{\rm simple\ mass\ roots}}
 \frac{\varphi(r)|\partial_r p_r|}{Z_{\rm abs}(r)}\,dU .                     \tag{4}
$$
Alternatively draw independent $U,V$ at masses $m,m+h$, respectively. Put $a=|p_m(U)p_{m+h}(V)|$ and $b=|p_{m+h}(U)p_m(V)|$. The statistic $(\sqrt a-\sqrt b)^2/(a+b)$, set to zero when $a+b=0$, takes values in $[0,1]$ and has mean $1-\mathcal A^2$. Indeed it is symmetric under exchanging the fields; integrating against the arithmetic mean of the two exchanged laws cancels $a+b$. Its variance is at most $\mathcal A^2(1-\mathcal A^2)$. Both measurements retain the distinct physical sea laws. Their precision at small $|h|$ still requires control of the rare-event probabilities.

At [zero bare mass](zero_sea_mass_boundary.md) the ordinary quadratic affinity coefficient exists and is strictly positive. The [shrinking negative-mass estimate](mesoscopic_ward_pfaffian_sign.md) controls the effect of removing the Pfaffian sign on the original normalized Ward readings.

[Exact checks](check_absolute_sea_response.py). Separate internal OpenAI Codex reviewer `transfer_review` checked the simple-root factor, domination, absolute continuity and swap statistic. Reviewer `scope_review` independently checked the fixed-mass normal box and the normalized lower bound. The original integrated lower-endpoint numerator and physical tuning margin remain open.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fbbc584be2d1fafa08311858cb1c562321fceddb
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L29
