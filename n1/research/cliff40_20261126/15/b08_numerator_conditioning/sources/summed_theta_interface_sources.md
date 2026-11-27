# Summed original theta interfaces at fixed physical source resolution

27 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/source_norm_research.
The translated auxiliary-tiling argument and final normalization/scope
review suggestions were contributed by /root. The reflected-mass
comparison and complete integration were authored by
/root/source_norm_research. Independent analytic review is separately
attributed to /root/mass_domain_research; all are internal AI roles.
Input PR166: 30810e06fc34b9fec1fdde22d1fe6f96723cf292.
This corollary uses the complete reflected-mass proof in
reflected_mass_full_sources.md. It does not locate a critical mass.

## 1. Parameters and the original interface

The base mass and inverse coupling are real and obey
\[
|m|\le1/2592,\qquad\beta\ge4,\qquad 3\mid N,\quad N\ge36.
\tag{1}
\]
The angle is in the already proved zero-free disk
\[
|\theta|\le\frac1{8N^4}
\left(\frac{1+m}{1+|m|}\right)^{3N^4},\qquad
|Z(m,\beta,\theta)|\ge\frac{854}{1575}Z(m,\beta,0).
\tag{2}
\]
All source norms and ordered coefficients are exactly those in the
companion proof. There are r complete compatible source tags. Fix
an auxiliary cube side L dividing every period, with \(p_L>r/2\).
The new estimates below concern real mass and coupling and this
complex angle disk. They do not infer mixed mass/coupling derivative
bounds from a reflected real-mass inequality.

The accepted theta-interface theorem proves, on each original link
circle \(U_e(s)=\exp(is\sigma_a)U_e\),
\[
\begin{aligned}
\operatorname{Var}^{\rm ess}_s e^{i\theta Q(U(s))}
&\le128|\theta|e^{4N^4|\operatorname{Im}\theta|},\\
\int dU\,(X_{e,a}e^{i\theta Q})\,f(U)
&=-\frac1{4\pi}\int dU\int_0^{2\pi}
             f(U(s))\,d_s e^{i\theta Q(U(s))}.
\end{aligned}
\tag{3}
\]
Here essential variation means the total variation of the
distributional derivative. Assigned values at isolated diagnostic
zeros are not extra jumps. These are the full finite complex
measures, including all interfaces.
The original derivative convention is \(d/ds=-2X_{e,a}\).

## 2. Translate the auxiliary cubes, leaving the original law fixed

For the link e in direction \(\mu\), translate the auxiliary cube
tiling so that its starting \(\mu\)-coordinate is the last coordinate
of one cube. Then e lies on cube boundaries and belongs to none of
their internal-link forms. Therefore every auxiliary eigenvalue
\(\lambda_L({\rm cube})\) in the existing local inverse theorem is
independent of \(U_e(s)\).

This translation changes only an auxiliary estimate. All original
links, including e and every thermal sign, remain in the physical
Dirac matrix and gauge action. A translated internal \(L^4\) grid
is contractible, also when it crosses the periodic coordinate cut;
the original thermal signs on that grid are a vertex-sign
coboundary. Diagonal sign conjugation removes those internal
signs, preserves its eigenvalues and preserves every restricted
source Gram norm. Thus the old inverse-moment constants are
unchanged, with the full physical seam retained. A cube form is positive for almost
every choice of its internal Haar links. Since e is not internal,
the union of the exceptional cube-kernel sets is null in the other
link variables. The orbit-disintegrated interface variation in
(3) is bounded by its uniform displayed variation times those
other Haar measures, so it assigns these sets zero mass. One may
first restrict to the orbit-invariant sets where the inverse-gap
majorant is bounded by a finite level, apply the measure
inequalities and Fubini there, and then increase that level.
Monotone convergence applies to the absolute integrals.

Require the deterministic source budget \(B_F\) to bound the source
on every such translated tiling. The actual hierarchical rows have
this property with no extra constant: their old exact calculation is
\[
(F_b|_{\rm cube})(F_b|_{\rm cube})^\dagger
 =a^5R^{-8}n_{\rm cube}I_{12},\qquad
\sum_{\rm cubes}a^5R^{-8}n_{\rm cube}=a/R^4.
\tag{4}
\]
Here \(n_{\rm cube}\) counts the fine sites in the intersection of the
source block with the auxiliary cube. These counts partition the
same original source sites for every translation. Stacked physical
blocks therefore still have \(B_F\le a\sum_j R_j^{-4}\), including
overlaps, full spinors, all adjoint colors, and all actual gauge paths.

At the reflected mass the old sectorial and local-form inequalities give
\[
\|FD_W(|m|)^{-1}F^\dagger\|
\le\sum_{\rm cubes}\frac{b_{\rm cube}}{\lambda_L({\rm cube})}.
\tag{5}
\]
Every quantity on the right is constant along the chosen e orbit.
The source matrix itself need not be constant or polynomial on that
orbit. Combining (5) with the companion reflected-mass comparison
gives the pointwise bound
\[
\boxed{\displaystyle
\|P_m(U)\|_t\le
\frac{\operatorname{Pf}(CD_W(|m|;U))}{\operatorname{Pf}(C)}
\left(1+t\sum_{\rm cubes}
          \frac{b_{\rm cube}}{\lambda_L({\rm cube})}\right)^{r/2}.}
\tag{6}
\]
This is the step that retains arbitrary gauge dependence of F.

## 3. Only the positive vacuum Pfaffian pays the circle price

The original positive reflected-mass Pfaffian has circle degree four.
The already proved weighted circle estimate at real \(\beta\) is
\[
\sup_s e^{-\beta S_W(U(s))/4}
\frac{\operatorname{Pf}(CD_W(|m|;U(s)))}{\operatorname{Pf}(C)}
\le96\pi\beta\int_0^{2\pi}\frac{ds}{2\pi}
e^{-\beta S_W(U(s))/4}
\frac{\operatorname{Pf}(CD_W(|m|;U(s)))}{\operatorname{Pf}(C)}.
\tag{7}
\]
The factor in parentheses in (6) is independent of s and can be
multiplied into (7) before integration. Thus no circle-degree claim
is made for the gauge-dependent real probe or for F.

The full exterior Hilbert norm satisfies the triangle inequality.
Apply it to the interface integral (3), use (6)--(7), and expand the
finite binomial. The same original positive-vacuum local inverse
moments used in the companion proof yield
\[
\boxed{\begin{aligned}
&\left\|\frac1{Z(m,\beta,\theta)}
 \int e^{-\beta S_W/4}(X_{e,a}e^{i\theta Q})P_m(U)\,dU\right\|_t\\
&\le\frac{2419200}{427}\,
\beta|\theta|e^{4N^4|\operatorname{Im}\theta|}
\left(\frac{1+|m|}{1+m}\right)^{6N^4}\\
&\quad\times\left[
1+M(g)^{4(L-1)L^3}
\sum_{j=1}^{r/2}\binom{r/2}{j}
 (1024L^6tB_F)^j\frac{p_L}{p_L-j}
\right].
\end{aligned}}
\tag{8}
\]
The constants are exactly
\[
\frac{128}{4\pi}\,96\pi=3072,\qquad
3072\frac{1575}{854}=\frac{2419200}{427}.
\tag{9}
\]
They include the original physical partition at the same theta.
The same proof bounds any degree-\(2k\) coefficient by replacing the
last bracket in (8) with
\[
(1024L^6B_F)^k
\left[
1+M(g)^{4(L-1)L^3}
\sum_{j=1}^{r/2}\binom{r/2}{j}\frac{p_L}{p_L-j}
\right].
\tag{10}
\]
This uses an auxiliary probe value to estimate a coefficient and
does not shrink any prescribed external source radius.
An arbitrary bounded gauge spectator costs its actual pointwise
supremum, including its values on the interfaces. For actual
hierarchical source rows these values are their ordinary continuous
values. A merely measurable spectator requires a specified
representative.

For comparison, the complete ordinary normalized theta source
polynomial, without \(X_{e,a}\), obeys the companion bound (19)
multiplied by
\[
\frac{1575}{854}e^{4N^4|\operatorname{Im}\theta|}.
\tag{11}
\]
Its integrated empty coefficient is exactly one. Its absolute
disintegrated empty coefficient is bounded separately as in the
companion proof. Equations (8)--(11) cover the full finite tag
polynomial at every fixed prescribed set of radii.

## 4. All original Ward link, color and endpoint sums

The original theta Ward contribution is
\[
\frac g{Z(m,\beta,\theta)}
\int dU\,d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_{e,a}v_e^aX_{e,a}e^{i\theta Q}\right]O,
\tag{12}
\]
with the complete tangent
\[
v_{x\mu}^a=\frac g2\left[
\lambda_x^{aT}C\gamma_\mu\xi_x+
(\operatorname{Ad}U_{x\mu})^{ab}
\lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right].
\tag{13}
\]
All four spinor entries, both endpoints, the transported adjoint
color, the original order of odd factors and the seam sign remain.
The norm of \(\xi_x\) below is the Euclidean norm of its complete
four-spinor coefficient after retaining that original ordering.

Take q complete twelve-output physical source blocks of sides
\(R_1,\ldots,R_q\). For a source subset I of odd cardinality
\(|I|=2k-1\), let \(I_j\) be its tags belonging to block j.
Rescale the auxiliary row for each block by \(R_j^2/\sqrt a\);
this makes its cube budget one while the coefficient retains
exactly
\[
\prod_{j=1}^q(a/R_j^4)^{|I_j|/2}.
\tag{14}
\]
This is a device in the estimate, not a change of physical source
normalization or radius.

Each endpoint row in (13), before its factor \(g/2\), has norm
\(\|\xi_x\|_2\) or \(\|\xi_{x+\mu}\|_2\), since C, every
\(\gamma_\mu\), and every adjoint transport are unitary.
Its complete four-row charge/chirality enlargement has deterministic
cube budget at most four times the squared row norm. Dividing these
four auxiliary rows by twice that norm gives one more unit budget;
the ordered coefficient keeps the factor \(2\|\xi\|_2\).
A zero endpoint spinor contributes zero directly.

Thus (10) applies with
\[
r=12q+4,\qquad B_F\le q+1,\qquad p_L>6q+2.
\tag{15}
\]
The complete sum of endpoint norms is
\[
\sum_{x,\mu,a}
(\|\xi_x\|_2+\|\xi_{x+\mu}\|_2)
=24\sum_x\|\xi_x\|_2
\le24N^4\max_x\|\xi_x\|_2.
\tag{16}
\]
The equality includes four directions, three colors, and both
endpoints. Since \(\beta g^2=4\), (8)--(16) give the following
bound for the complete degree-I coefficient of (12):
\[
\boxed{\begin{aligned}
&\frac{232243200}{427}\,
N^4|\theta|e^{4N^4|\operatorname{Im}\theta|}
\left(\frac{1+|m|}{1+m}\right)^{6N^4}
\max_x\|\xi_x\|_2\\
&\quad\times[1024L^6(q+1)]^k
\prod_{j=1}^q(a/R_j^4)^{|I_j|/2}\\
&\quad\times\left[
1+M(g)^{4(L-1)L^3}
\sum_{j=1}^{6q+2}\binom{6q+2}{j}\frac{p_L}{p_L-j}
\right].
\end{aligned}}
\tag{17}
\]
Its normalization factor is
\[
\frac{2419200}{427}\times
\underbrace{4}_{\beta g^2}\times
\underbrace{24}_{\text{link/color/endpoints}}
=\frac{232243200}{427}.
\tag{18}
\]
The factor two from source-row completion has canceled the one-half
in the original tangent. Even I, including the empty set, vanish
by fermion parity in this particular Ward contribution.

## 5. Full fixed-radius sum and exact limitations

On the existing common tube and angle disk
\[
-\frac1{12N^4}\le m\le\frac1{2592},\qquad
|\theta|\le\frac1{16N^4},
\tag{19}
\]
the mass ratio is at most four and
\(e^{4N^4|\operatorname{Im}\theta|}\le4/3\).
Thus the first line of (17), without the spinor norm, is at most
\[
\frac{232243200}{427}\frac1{16}\,4\,\frac43
=\frac{77414400}{427}.
\tag{20}
\]
Multiply (17) by \(\prod_{A\in I}\rho_A\) and sum over every odd
subset of the original \(12q\) physical tags. There are finitely
many terms, every prescribed \(\rho_A>0\) is fixed, and all terms
retain their exact factor \(a^{|I|/2}\).
At \(a=\ell/N\), \(g_N^2=K_0/\log N\), and for original lattice
spinor test coefficients with uniformly bounded
\(\max_x\|\xi_x\|_2\), the finite-binomial argument of the
companion proof shows that this complete Ward source norm
tends to zero. In (23) of the companion proof use exponent \(|I|/2>0\);
the same elementary maximum proof works for every positive real
exponent. This is a fully summed statement with the original link,
color, spinor and source costs included.

The original current normalization in
dependencies/current_and_ward.md, section 5, fixes the physical
supersymmetry parameter by
\[
\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys}.
\tag{21}
\]
Substituting this actual normalization into (17) gives exactly
\[
a^{|I|/2}\max_x\|\xi_{{\rm cell},x}\|_2
=a^{(|I|-1)/2}\max_x\|\xi_{{\rm phys},x}\|_2.
\tag{22}
\]
At uniformly bounded physical parameter, the same vanishing proof
therefore applies to every odd degree \(|I|\ge3\). At degree
\(|I|=1\), the right side has no positive power of a. Its finite
moment bracket can still grow with \(\log N\). The complete
physical-parameter Ward norm, which retains this linear
coefficient, is bounded by the explicit formula (17) with (22);
its vanishing is not proved.

This assertion concerns the stated physical block-source algebra.
Additional original clovers remain in a source row and must pay
their actual row budget. For example, the complete four-plaquette
dimensionless clover has fundamental operator norm at most one:
each of its four differences has norm at most two, with prefactor
one-eighth. Its three color coefficients have Euclidean norm at
most two. The six-plane Clifford contraction therefore has
operator norm at most twelve. A physical fine clover contributes
the additional factor \(12a^{-2}\), and a four-row compatibility
completion can multiply its source budget by
\(4(12a^{-2})^2=576a^{-4}\). Those costs are not deleted, so the
displayed fixed-block vanishing theorem does not assert uniformity
for unrenormalized fine-curvature composites.

The reflected-mass normalization multiplier remains explicit on
the full signed cap. The companion proof (24)--(25) shows that
the uniform narrow tube is outside any family satisfying the
previous visible odd-thermal-weight hypothesis at fixed \(K_0>0\).
No critical-domain inclusion, renormalized fine-current norm,
conditional coarse-field supremum, compatible interacting
trajectory, or B08 closure follows. No extra theta-zero credit is
requested.
