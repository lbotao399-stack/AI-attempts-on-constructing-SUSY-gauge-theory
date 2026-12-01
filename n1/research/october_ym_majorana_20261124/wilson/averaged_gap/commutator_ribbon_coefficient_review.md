# Complementary plaquette commutator and its one-step ribbon

Issue 149, B08.3.4. Independent calculation by OpenAI Codex for Li Botao. Use the original unrestricted positive Wilson–Majorana law at $m=1/2592$, $\beta=4\log N/K$, and the Euclidean unit-quaternion chord $|U-1|^2=2(1-\operatorname{tr}_{\mathbf2}U/2)$. Let $P,Q$ be positively oriented elementary plaquettes in complementary coordinate planes at one base site. The commutator convention is $C=PQP^{-1}Q^{-1}$.

**One base.** Put $X=\sqrt\beta\,\operatorname{Im}P$ and $Y=\sqrt\beta\,\operatorname{Im}Q$. In the quaternion orientation with vector product $p q=-p\cdot q+p\times q$ for imaginary $p,q$,
$$
 (C-1)QP=PQ-QP=2\beta^{-1}X\times Y,\qquad
 \beta^2|C-1|^2=4[(X\cdot X)(Y\cdot Y)-(X\cdot Y)^2].
$$
The [four-rooted-face comparison](positive_mass_ribbon_fourth_moment.md) applies to both terms, including the two repeated plaquettes. The additive Maxwell curvature in one color has covariance the projection onto exact two-cochains. For planes $12$ and $34$ the diagonal Fourier symbols are $(b_1+b_2)/(b_1+b_2+b_3+b_4)$ and its complement, where $b_i=1-\cos k_i$ in the four lattice axes. Their mixed symbol vanishes: the two curl rows involve disjoint link components. The mean of either diagonal symbol is $1/2$ by coordinate permutation. Maxwell $X,Y$ are consequently independent vectors, each with three independent components of variance $1/2$. Thus
$$
 \lim_{N\to\infty}\beta^2\mathbb E|C-1|^2
 =4\left[(3/2)^2-3/4\right]=6 .
$$

**One-step translation.** Translate both plaquettes by a unit step in axis $j$, in their original orientations and order. Parallel transport both back to the first base along the same link and denote their holonomies by $P',Q'$, their scaled imaginary vectors by $X',Y'$ and their commutator by $C'$. The ribbon following the bottom commutator and the reversed, transported top commutator has squared chord $|C(C')^{-1}-1|^2=|C-C'|^2$. The connector is used by conjugation before comparing the two sites.

Right multiplication by $(QP)^{-1}$ in the first identity gives
$$
 |\beta(C-1)-2 X\times Y|
 \le 2\beta\,|P-1|\,|Q-1|\,(|P-1|+|Q-1|).
$$
Hölder and the physical one-face sixth chord moment bound the $L^2$ norm by $C_m\beta^{-1/2}$, equally for the primed square. The one-face fourth moments bound $\|X\times Y\|_{L^2}$ uniformly. The squared ribbon therefore differs in expectation after scaling by $\beta^2$ from $4\mathbb E|X\times Y-X'\times Y'|^2$ by at most $C_m\beta^{-1/2}$. This argument uses only transported plaquette chords and remains valid if some paths share links. [Physical plaquette moment estimate](positive_mass_curl_entropy.md)

For the cross term the identity
$$
 (X\times Y)\cdot(X'\times Y')
 =(X\cdot X')(Y\cdot Y')-(X\cdot Y')(Y\cdot X')
$$
puts every observable within the four-face comparison at the single common root. Write $c_j$ for the lattice Fourier coefficient of the first diagonal Maxwell symbol at that unit step. The second diagonal symbol has coefficient $-c_j$ since the constant symbol has zero Fourier coefficient at nonzero displacement. All cross-plane covariances are zero. Independent Maxwell colors and Gaussian fourth moments give
$$
 \mathbb E_{\rm Maxwell}(X\times Y)\cdot(X'\times Y')
 =(3c_j)(-3c_j)-3c_j(-c_j)=-6c_j^2 .
$$
Each of the two self terms equals $3/2$. Hence, for the stated traversal,
$$
 \lim_{N\to\infty}\beta^2\mathbb E|C(C')^{-1}-1|^2
 =4(3+12c_j^2)=12+48c_j^2 .
$$
The four-face error for fixed paths is at most $C_{m,\gamma}\beta^{-\gamma}$ for every $0<\gamma<1/11$. The sixth-moment remainder fits this rate.

**Size of the unit-step effect.** By coordinate permutation and complementation it suffices to take $j=1$ in plane $12$. Let $s=\cos k_1$, $B=b_3+b_4$ and $H=1+b_2+b_3+b_4$ for uniform independent momenta on $[-\pi,\pi]$. The first diagonal symbol is $1-B/(H-s)$. Averaging the Fourier factor $s$ under $s\mapsto-s$ gives exactly
$$
 -c_1=\mathbb E\frac{B s^2}{H^2-s^2}.
$$
Here $\mathbb E s^2=1/2$, $\mathbb E s^4=3/8$ and $\mathbb EB=2$. Substituting $H=4-\cos k_2-\cos k_3-\cos k_4$ yields $\mathbb E(BH^2)=32+3+8=43$. Cauchy–Schwarz now gives
$$
 |c_j|\ge
 \frac{(\mathbb E B s^2)^2}{\mathbb E[B s^2(H^2-s^2)]}
 =\frac1{43/2-3/4}=\frac4{83}.
$$
The ribbon coefficient thus exceeds the independent-copy value $12$ by at least $768/6889$. Both coefficients concern fixed local Wilson loops in the original law. The B08 endpoint criterion additionally requires the long-time signed clover–gluino Ward products.

**Four-leaf clover at the marked site.** In [the physical curvature routine](../ward_ensemble/wilson_gauge.py), $F_{\mu\nu}$ is one half of the sum of the four rooted positive plaquette imaginary vectors around the site; the four walks are cyclic rotations of the same oriented boundary. In the plaquette-center Fourier convention their half-sum has real multiplier $2\cos(k_\mu/2)\cos(k_\nu/2)$. Thus the one-color variance $v$ of the limiting $\sqrt\beta F_{\mu\nu}$ is
$$
 v=\mathbb E\frac{W(b_\mu+b_\nu)}{D},\qquad
 W=(1+\cos k_\mu)(1+\cos k_\nu),\qquad
 D=b_0+b_1+b_2+b_3 .
$$
Here the four momentum axes are labeled $0,1,2,3$ as in the worker; the expectation uses their independent uniform measures. Two different clover planes at the marked site have zero covariance: reflection of any axis belonging to exactly one of them negates their product, and the equal-weight four-leaf stencil is centered at the reflection site. All six planes therefore have independent centered Gaussian color vectors in the Maxwell law.

Write $w=W(b_\mu+b_\nu)$. Then $\mathbb Ew=1$ and $\mathbb E(wD)=7/2$. Indeed $\mathbb E[W(b_\mu+b_\nu)^2]=3/2$ and the other two independent coordinates contribute $2$. Weighted Cauchy–Schwarz gives $v>2/7$, strictly because $D$ varies on the support of $w$. For a sharper bound, under probability density $w$ the distribution of $D$ is the same under exchange of $\mu,\nu$ in its two summands. In the first summand $\cos k_\mu$ has density proportional to $1-\cos^2 k_\mu$, the distinct $\cos k_\nu$ has density proportional to $1+\cos k_\nu$, and the remaining coordinates retain their original laws. The four cosines then have respective variances $1/4,1/4,1/2,1/2$. Only the second has a nonzero third centered moment, $-1/8$. Hence, putting $a=7/2$,
$$
 \mathbb E[w(D-a)^2]=3/2,\qquad
 \mathbb E[wD(D-a)^2]=a(3/2)+1/8=43/8 .
$$
Expanding $1/D=1/a-(D-a)/a^2+(D-a)^2/(a^2D)$ and applying Cauchy–Schwarz again gives
$$
 v>\frac2{7}+\frac{(3/2)^2}{(7/2)^2(43/8)}
   =\frac{674}{2107}.
$$
Expanding each clover into its four leaves puts the quartic below exactly within the physical comparison, with no nonlinear remainder:
$$
 \lim_{N\to\infty}\beta^2\mathbb E
 \big[|F_{01}|^2|F_{23}|^2-(F_{01}\cdot F_{23})^2\big]
 =6v^2>\frac{2725656}{4439449}>\frac{24}{49}.
$$

At displacement $z$, transport both clovers at the second site by the same prescribed link path to the first. For plane labels $I,J,K,L$ denote by $C_{IK}(z)$ the one-color Maxwell covariance of the site-centered clovers in planes $I$ and $K$, including both clover filters. Wick contraction in three colors gives
$$
 \lim_{N\to\infty}\beta^2\mathbb E
 \big[(F_I\times F_J)(0)\cdot(F_K\times F_L)(z)_{\rm transported}\big]
 =6\,[C_{IK}(z)C_{JL}(z)-C_{IL}(z)C_{JK}(z)] .
$$
This holds on each fixed path. On paths within the four-face theorem's total length and diameter bound, the comparison with the displayed displaced Maxwell value has absolute error at most $C_{m,\gamma}\beta^{-\gamma}$, $0<\gamma<1/11$. For $I=K=01$, $J=L=23$ the mixed covariances vanish at all offsets. The two diagonal clover covariance symbols contain different filters $W$, so their sum no longer equals the constant plaquette symbol.

An independent exact Fourier-moment calculation using the Chebyshev polynomial $T_{128}$ of the first kind, $s=1-D/4$, and the residual $R=(1-T_{128}(s))/(128^2(1-s))$ with $\mathbb ER^2<32\cdot10^{-9}$ encloses $10^6(12+48c_j^2)$ in $(12227699,12227700)$ and $10^6(6v^2)$ in $(703130,703131)$.
