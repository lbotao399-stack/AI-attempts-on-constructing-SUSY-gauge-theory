# Independent review of the funded Wilson minor and character bounds

Independent OpenAI Codex AI scope review of the [fixed-field derivative calculation](funded_wilson_minor_jets.md). I checked the October source at `3456e5e75cf8d4cd558955a5c7638fba2d68f464` and the Wilson–Majorana source convention at task input `89883eb680349cbf972797cf2f17c6028613005b`.

**The paid frame.** Write $x=\widehat\beta_m$, $L$ for the outgoing block, $y=x+G.\mathrm{slopeConstant}\log L$, $B=\lceil(\log x)^2\rceil$, and $n=PK$ for the product of the actual budget power and order. The funded frame uses the adjacent pair $(J(m+1),J(m))$ at the toll $x$. The comparison `pays m` meets the entry threshold, `step_paid` supplies this stage pair, and grade zero is always admissible. In `modest` the probe has exponent zero on $L$. The remaining factors obey $y^{-Q.\mathrm{rate}}\ge1$, $\mathrm{coinFee}>0$, and $\mathrm{host}\ge1$ by its displayed definition and $\mathrm{orbitCost}\ge1$. The substitution for the actual coarse stage gives
$$
  2[4(2B+1)]^n 2^n n! e^{1/2}\le y,\qquad
  1\le y/x\le 1+G.\mathrm{slopeConstant}\,\log\log(x)/x .
$$
The second inequality uses the separate funded block constraint $L\le\log x$. In particular $n/\log x\to0$, and for $d\le B$ one has $(1+d)^P\le y^{1/K}\le(2x)^{1/6}$ eventually. With $K\le\log(2x)/\log4$ this pays every length $h\le x^{1/3-\epsilon}$ after multiplication by the threshold $t=x^{-1/2}e^{(\log\log x)^2}$ and $K$, for every fixed $0<\epsilon<1/3$. [Frame inequality](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Log/Silken.lean#L22-L35) · [Actual stage substitution](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Log/VelourL.lean#L33-L45) · [Charge and price definitions](funded_wilson_minor_jets.md)

**The occupied coordinates.** Exterior sixth mass coefficients exhaust all twelve odd variables at each selected site. The product of the exterior site charge Pfaffians cancels the corresponding part of the fixed full normalization. In a fixed ordering, further coordinate insertions leave their complementary principal Pfaffian with the sign of the permutation of the Grassmann variables and the fixed remaining charge denominator. Odd complements vanish. In particular the calculation extends to a singular Wilson field. Each term of a $2q$-coordinate principal Pfaffian uses $q$ matrix entries whose field-dependent factors are single adjoint links or inverses. Both endpoints of every surviving hop belong to the retained sites. For a scalar October payload these sites must be in its authorized support and any remaining color indices must be contracted invariantly or averaged by local gauge transformations. [Original normalized Gaussian](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md#L25-L44) · [Exact character coefficients](saturated_wilson_contours.md)

**All ordered slots.** On a positive stored link the traceless anti-Hermitian $2\times2$ generator has eigenvalues $\pm i\|A_e\|$, because its squared Frobenius norm is $2\|A_e\|^2$. Its spin-$s$ image therefore has operator norm $2s\|A_e\|$. Left increments multiply the link on the left and its inverse on the right with the opposite generator. An ordered derivative of a word of $h$ factors has at most $h$ choices at each insertion, including repeated use of a factor. For a literal character $a_s\chi_s$, let $u=2sh t(1+d)^P$ where $d$ bounds the distances of the stored starting sites. Its order-$j$ price is at most $|a_s|(2s+1)u^j$. At the identity gauge field the order-zero price equals $|a_s|(2s+1)$, and the field is healthy since every plaquette has zero chord. Thus the supremum through the actual order $K$ has the stated exact value once $u\le1$. The character extraction requires the induced cycles and seam conventions of its fixed-field identity. An open coordinate minor obeys the analogous numerical bound with $u=2qt(1+d)^P$ and its own scalar majorant.

For a product with an ordinary slot the $j$ ordered differentiations split among the two factors in $\binom{j}{i}$ ways for a given number $i$ assigned to the multiplier. The order within each factor is preserved. With the slot majorant $w$ the product bound is thus its scalar majorant times $w(1+u)^j$. Uniform $Ku\to0$ gives $(1+u)^K\to1$. Support is unchanged when the probes are contained in the slot. An additional uniform sum over patches, the original signed hierarchy, and a compact tail prefix shared by all RG steps would each require a separate estimate. [Ordered direction and supremum](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L113-L168)

**A larger radius paid by the same factorial.** Put $v=\log x$. Taking logarithms of the first displayed bound and using $\log(n!)\ge n\log n-n$ gives
$$
\limsup_{m\to\infty}\frac{n\log v}{v}\le\frac13.
$$
Indeed $n\log v/v$ is bounded because $\log[4(2B+1)]/\log v\to2$. On any subsequence on which $n\log v/v$ has a strictly positive limit, $\log n/\log v\to1$. The factorial and the shift factor together then contribute at least three times this limit to $\lim \log y/v=1$. As $K\ge6$ this yields $\limsup P\log v/v\le1/18$. For $0<a<9$, every patch contained in periodic max-radius $d+1$ with $d\le v^a$ has $q\le6(2d+3)^4$. Each induced single contour with all stored starting sites at radius $d$ has distinct vertices in radius $d+1$, so its length $h$ obeys the same cardinality bound. Uniformly over these physical probes,
$$
 \limsup_{m\to\infty}
 \frac{\log[K(1+q+h)t(1+d)^P]}{\log x}
 \le-\frac12+\frac{a}{18}<0 .
$$
Here $\log K$, $\log(1+q+h)$ and $(\log v)^2$ divided by $v$ all tend to zero. Thus the actual product derivative multiplier tends to one also on every such growing radius. The field-independent cofactor majorant retains its original dependence on the number of remaining coordinates.

**Single-face counterterm and its funded size.** For $p=1-\operatorname{tr}_2 H/2$ on a plaquette with holonomy $H$, putting $z=1-p$ gives $\chi_1=4z^2-1$ and $\chi_2=16z^4-12z^2+1$. Consequently
$$
 \chi_1=3-8p+4p^2,\qquad
 \chi_2=5-40p+84p^2-64p^3+16p^4 .
$$
The extracted constant for an additive action term $a_1\chi_1+a_2\chi_2$ is $3a_1+5a_2$, and the shift of its Wilson coefficient is $-8a_1-40a_2$. An insertion $\exp(a_1\chi_1+a_2\chi_2)$ in the Boltzmann weight reverses both action shifts. On the elementary face the site-mass coefficients themselves carry $a_1=1/2$ or $a_2=1/16$ before multiplication by the imposed source amplitudes.

Suppose the face vertices belong to the support, its stored links satisfy the fixed anchor radius $d$, and the field is healthy on the support. Then $0\le p=\mathrm{chord}(H)^2/2\le t^2/2$. For one insertion the derivative of the trace is a sum over four traceless skew generators transported to the start of the word. In each term subtract the identity from $H$ under the trace. Frobenius Cauchy–Schwarz gives the product of the normalized generator norm and $\mathrm{chord}(H)$. For $j\ge2$ the ordinary word bound applies. With $v=4t(1+d)^P$ these give
$$
 |D^j p|\le v^j t^{\max(2-j,0)}\qquad(0\le j\le K).
$$
For an integer $\ell\in\{2,3,4\}$, distribute $i$ derivatives among the $\ell$ factors of $p^\ell$. The sum of the remaining threshold exponents is at least $\max(2\ell-i,0)$. For a slot with majorant $w$, distributing the other derivatives onto it gives the following bound, uniform through order $K$,
$$
 w\sum_{i=0}^K\binom Ki (\ell v)^i t^{\max(2\ell-i,0)}
 \le w C_\ell(t+K\ell v)^{2\ell}\exp(K\ell v).
$$
For $i<2\ell$ use $\binom Ki\le K^i/i!$. For $i\ge2\ell$ factor out $(K\ell v)^{2\ell}$ and sum the exponential series. Equation (2) now bounds the whole residual, per bounded amplitude and per unit slot majorant, by $C_\epsilon x^{-2+\epsilon}$ for each $\epsilon>0$. At the identity, $p=Dp=0$, hence $p^\ell$ and its full quadratic germ vanish. The scalar polynomial is globally defined; its small price uses the healthy-field constraint. [Healthy face test](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L33-L41) · [Plaquette normalization](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L112-L118)

The actual run furnishes `R.kit.pledging.conducts.hearing.early`. At the true stage pair $(j,i)=(J(m+1),J(m))$, its `agrees` field gives a quotation with $1\le E(j,i)$. Its `pre` field, the acquired floor and positivity of credit imply
$$
 8\le8E(j,i)\le \mathrm{credit}(G,\mathrm{params}_m)\, L
 \le\mathrm{credit}(G,\mathrm{params}_m)\log x .
$$
Multiplying by the actual allowance $x^{-11/10}$ bounds the reset forecast below by $8x^{-11/10}/\log x$. The campaign multiplier $T.\mathrm{pay}$ is strictly positive for the fixed campaign. Thus the residual price divided by $T.\mathrm{pay}\,\mathrm{forecastE}$ tends to zero, using any $0<\epsilon<9/10$. The early anchored sum carries precisely $\exp[(100+3)\,\mathrm{coverNumber}(B,S)]$. A face support fits in a single radius-$B$ ball once $B\ge1$, by centering at any vertex. That periodic max-ball is connected under unit coordinate steps, so the nonempty face has cover number one. The same conclusion holds for uniformly finitely many such costs per anchor, or for fixed larger supports with uniformly bounded covering number and multiplicity. This establishes a paid regular remainder. Equality of the full density after masking would additionally require its contribution on flagged fields, and the signed interacting campaign requires its own shooting estimates. [Purchased pre-price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/V9_JOINT_ENDPOINT_LOAD/Heir/Afford.lean#L45-L55) · [Quotation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/V9_JOINT_ENDPOINT_LOAD/Heir/Choirs.lean#L23-L27) · [Forecast](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Opening.lean#L69) · [Early exponent](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Quotes.lean#L21-L25)

**Flagged fields at the microscopic Wilson input.** The fully saturated unit coefficient integrates to the pure gauge partition. Dividing the exterior-saturated gauge integral by this unit-coefficient integral therefore gives the ordinary isotropic pure Wilson expectation; equivalently, the common signed partition cancels in the ratio of the two source expectations. Suppress the Fock factor in the positive transfer proof. Reducing the coefficient of one temporal plaquette from $\beta$ to $\beta/2$ gives the multiplier $\exp(\beta p/2)$ whose relative convolution norm is at most $2^{3/2}$. Every orientation can be made temporal by an axis permutation of the periodic cubic pure lattice. Write $M=\exp[(\log\log x)^2]$ for the monitor. A bad plaquette has $p>t^2/2$ and $\beta\ge x/2$ on the original finest band, hence
$$
 \Pr(\mathrm{chord}(H)>t)
 \le 2^{3/2}e^{-\beta t^2/4}
 \le 2^{3/2}e^{-M^2/8}.
$$
Six planes with up to four placements through a given site give
$$
 \Pr(\neg\mathrm{Healthy}(t,X))\le24|X|\,2^{3/2}e^{-M^2/8}.
$$
The two character remainders without the source coefficients obey $0\le4p^2\le16$ and $0\le84p^2-64p^3+16p^4\le80$ on $0\le p\le2$. In the second inequality the factor after $p^2$ is $16(p-2)^2+20$, and $\chi_2-5+40p\le80$. For an insertion $Y$ equal to a bounded residual times the flag indicator, its pure $L^1$ norm is at most its global supremum times the displayed probability. Even after an amplitude and support cardinality growing as any fixed power of $x$, this bound divided by the calendar's $\exp[-M^{1/5}]$ tends to zero. Indeed $M^2/\log x\to\infty$. This is a per-support statement; the full physical torus may have exponentially many sites in $x$. The derivative budget for a general additional regular slot controls it only on healthy fields. [Physical transfer and all temporal plaquette tilts, equations (3)–(4)](../wilson/signed_window/temporal_plaquette_transfer.md) · [Microscopic band and forced allowance](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L80-L86)

For the positive normalized history, the propagated insertion relative to each pure marginal is $\mathbb E[Y\mid U_j]$. It is also the conditional expectation on the entire already visited coarser history, by the Markov property. Writing $j=0$ for the coarsest field and $j=N$ for the original input, the increasing coarse-to-fine filtration therefore gives
$$
 \sup_j\mathbb E|\mathbb E[Y\mid U_j]|\le\mathbb E|Y|,\qquad
 \Pr\!\left(\max_j|\mathbb E[Y\mid U_j]|>\eta\right)
 \le \eta^{-1}\mathbb E|Y|\qquad(\eta>0).
$$
These statements apply along one visited chain at every depth and allow $\eta=\exp[-M^{1/5}]$. The conditional densities at exceptional prescribed target fields, derivatives of masked densities, and the forced activity ledger require their own bounds. [Ordinary pure pushes and conditioning on the history](selected_history_comparison.md)

The simultaneous positive convolution estimate also controls multiple prescribed flags. Set $\rho=2^{3/2}\exp(-\beta t^2/4)\le1$ at sufficiently weak coupling. Among $k$ specified distinct plaquettes at least $\lceil k/2\rceil$ share some coordinate axis, since each face has two axes. Take that axis as time. Applying all their tilts together shows that the probability of all $k$ plaquettes being bad is at most $\rho^{\lceil k/2\rceil}$. For $r$ prescribed flagged sites, choose a witnessing incident bad face at each site. There are at most $24^r$ such assignments and each uses at least $r/4$ distinct faces. For any site set $X$ and real $u\ge0$, expansion over subsets consequently gives
$$
 \Pr(S\subset\mathrm{flags})\le(24\rho^{1/8})^{|S|},\qquad
 \mathbb E\exp(u|X\cap\mathrm{flags}|)
 \le[1+(e^u-1)\min(1,24\rho^{1/8})]^{|X|}.
$$
Each bound follows in the finite original pure measure, using its isotropic cubic symmetry and the simultaneous electric transfer estimate.
