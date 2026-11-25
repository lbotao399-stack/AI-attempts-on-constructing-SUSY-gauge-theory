# Exact high-charge source rate at identity terminal links on the logarithmic trajectory

Li Botao, human operator. Calculation by OpenAI Codex. Use either original native action with fundamental admissibility, the periodic adjoint Majorana gluino, and the exact pushforward by ordered straight terminal products. At fine side $N$, write $V=N^4$. Let $b=3^j\ge3$ divide $N$, $V_c=(N/b)^4$, and $d_b=9(V-V_c)$. Fix every terminal link to the identity, and integrate all terminal fermions. All conditioned integrals below use the same disintegrated product Haar. In particular $Z_0(g;I)$ denotes the true massless vacuum on this fiber.

For the complete original continuum source polynomial $P_U$, let $\|P_U\|_t$ denote its exterior Hilbert norm from [the positive source identity](../../../stage30_20261124/infrared/full_source_mass_envelope.md). Allow up to $C V$ output rows, operator norm at most $C$ in cell units, and fixed $t>0$. Write
$$
\mathcal E_N(A)=\frac{1}{Z_0(g;I)}
 \int_{\pi_bU=I,\;q(U)\in A}e^{-S_g(U)/g^2}\|P_U\|_t\,dH_I(U),
$$
where $q$ is the native instanton charge and $H_I$ is conditional Haar on the fine-admissible integration domain. On $g^2=K/\log N$ with fixed $K>0$, for any thresholds $Q_N>0$ with $Q_N/(Vg^2)\to\infty$, uniformly in all these depths and rows,
$$
\limsup_{N\to\infty}\frac{g^2}{Q_N}
           \log\mathcal E_N(\{|q|\ge Q_N\})\le-8\pi^2 .                \tag{1}
$$
Take the actual physical rows to be the complete covariant cell average $F=B$, with $t=2$ in cell units. For any sufficiently large triadic $B_0$ dividing $b$, write $q_*=2V/B_0^4$. Here $B_0$ is the flux period in fine cells; it can depend on $N$. If $B_0^4g^2\to0$, both limits exist:
$$
\lim_{N\to\infty}\frac{g^2}{q_*}\log\mathcal E_N(\{q_*\})
 =\lim_{N\to\infty}\frac{g^2}{q_*}\log\mathcal E_N(\{|q|\ge q_*\})
 =-8\pi^2 .                                                           \tag{2}
$$
In particular at fixed $B_0$, the limit of $(V\log N)^{-1}\log\mathcal E_N(\{q_*\})$ is $-16\pi^2/(K B_0^4)$. These quantities measure saturated massless insertions relative to their own genuine vacuum. The source-free massless integrand itself vanishes at nonzero charge.

## Two uniform normalizations on the conditioned fiber

Use the root-preserving Haar forest for [all finite native depths](conditioned_source_all_finite_depths.md). Each $b^4$ block has its own root. Choosing a coordinate-order monotone path to the root gives a forest of depth at most $4(b-1)$ containing the first $b-1$ edges on each outgoing coarse axis. After the forest links are set to one, the final edge on each outgoing coarse axis is fixed by its terminal value. The other $3(V-V_c)$ group links are independent Haar coordinates.

For small $0<g\le g_0$ independent of $b,N$ the massless lower bound is
$$
                       Z_0(g;I)\ge(cg)^{d_b}(g/N)^{60}.                \tag{3}
$$
Indeed use the [holomorphic site Pfaffian bound and radial interpolation](../../../../massless_partition_bound.md). Before forest fixing the trial has links $\exp(t_0 T_\mu)$ in directions $\mu=1,2,3$ off the coarse edge paths, all others identity, with $T_\mu$ the three anti-Hermitian Pauli generators and $t_0=cg/N$. The first variation on the twelve periodic constants equals $(1-b^{-3})d(T_1,T_2,T_3,0)$: in each direction exactly $V/b^3$ edges belong to the coarse skeleton, and only the mean of that link variation enters. The coefficient is uniformly invertible since $1-b^{-3}\ge26/27$. The complementary inverse bound $CN$ and its determinant lower bound $e^{-CV}$ give a Schur error of norm at most $C(1+N)t_0^2$. Choosing $c$ small gives the normalized site Pfaffian at least $e^{-CV}(g/N)^6$. Forest gauge changes a free trial link into a product of at most $8b+1$ trial links or their inverses. Its log norm is therefore at most $Cbt_0\le Cg$. All free-log cubes of half-width $g$ around this trial center stay in the uniform complex chart along radii of modulus at most three. On the real cube the gauge action is at most $CVg^2$ by the fundamental plaquette upper bound, and the lifted heat factor and product Haar Jacobian are bounded below by $e^{-CV}$. For a radial site Pfaffian with center modulus $a$ and disk supremum $M\le e^{CV}$ the cited interpolation gives $\int_{1/2}^1 |f(r)|dr\ge2^{-21} a^{10}M^{-9}$. The site Pfaffian is nonnegative on the real cube and the radial coordinate density there is $d_b r^{d_b-1}$. This proves (3), since $d_b\ge cV$.

For either gauge action the conditioned pure integral at any prescribed terminal field satisfies
$$
 \int_{\pi_b U=U_c}e^{-S_g/s^2}\,dH_{U_c}(U)
                 \le e^{CV}s^{d_b-12},\qquad 0<s\le s_0 .            \tag{4}
$$
Use coercivity $S_g\ge c\sum_p\|I-U_p\|^2$ on the fine-admissible field and integrate the resulting soft Wilson weight over the whole fiber. Its full-torus integral is at most $(Cs)^{9V-9}$ by the [independent Haar plaquettes](../../../../sector_normalization.md). Under its normalized law, the $V_c-1$ terminal links on any coarse tree have joint probability Haar. Independent gauges at its vertices act transitively on the tree values. For each of the other $3V_c+1$ terminal links, keep all fine bonds except its own final fine bond. The soft Wilson one-link conditional is a translated density proportional to $\exp(u\cos\theta)$ for some $0\le u\le C/s^2$. Its normalized supremum is at most $C(1+u)^{3/2}\le Cs^{-3}$, by integrating over the Haar ball of radius $(1+u)^{-1/2}$ about a maximizer. Conditional on those fine bonds the prescribed terminal link is a Haar translate of this last bond. Every other terminal value depends on the retained bonds alone. Conditioning on successively smaller collections of terminal values therefore preserves the same density upper bound, so their joint density is at most $(Cs^{-3})^{3V_c+1}$. The soft fiber integral is continuous in its terminal values by solving its disjoint final links before integration on the compact Haar product. The probability bound thus holds at every $U_c$. Multiplying the full soft partition by this density proves (4), since $9V-9-3(3V_c+1)=d_b-12$.

The [original bordered Pfaffian formula](../../../../gluino_source_mass_endpoint.md) bounds $\|P_U\|_t\le e^{CV}$ pointwise in the stated row class. Each ordered coefficient is its lifted heat weight times a bordered Pfaffian with at most $12V+CV$ rows. All its blocks have bounded operator norm by the original gapped inverse and the assumed row bound. The determinant square controls each minor including its normalization by $\operatorname{Pf}(2C)$; the sum of all weighted subset counts is $(1+t)^{CV}$ up to increasing the exponential constant. In particular (4) gives $Z_0(g;I)\le e^{CV}g^{d_b-12}$. For the intertwining rows $F=B$ the exact positive norm equals $\mathcal W(\not D_f+2B^\dagger B)=\mathcal W(L)$, with $e^{-CV}\le\mathcal W(L)\le e^{CV}$.

## Upper high-charge rate

The shifted curvature is on the original topological bundle. The Hodge inequality and the second positive scalar term of either [native gauge action](../../../../gauge_block.md) give $S_g\ge8\pi^2|q|$. For $0<\lambda<1$, split the exponential into its fractions $1-\lambda$ and $\lambda$. With $s=g/\sqrt\lambda$, (3) and (4) imply
$$
\mathcal E_N(\{|q|\ge Q_N\})\le
 e^{-(1-\lambda)8\pi^2 Q_N/g^2+CV}
 \lambda^{-(d_b-12)/2}g^{-12}(N/g)^{60}.                              \tag{5}
$$
On every nonempty tail $Q_N\le CV$ by the local bounded curvature or the unit-coupling plaquette upper bound. Put $R=Q_N/(Vg^2)$ and $\lambda=R^{-1/2}$. Then $s^2=g^2\sqrt R\le Cg$, and after multiplying the logarithm of (5) by $g^2/Q_N=1/(VR)$ its errors are bounded by $C(1+\log R)/R+C(\log N+|\log g|)/(VR)$. This proves (1), with the empty tail interpreted as log zero.

## A minimizing field in the exact terminal fiber

Let $U_*$ be the [tiled commuting flux field](hidden_flux_identity_fiber.md) of period $B_0$. It has $q(U_*)=q_*$, terminal links $I$, and only planes $12,34$ have nonzero elementary angles, both $2\pi/B_0^2$ in the first fundamental line. We claim that on the original finite reconstruction
$$
                             S_g(U_*)=8\pi^2q_* .                      \tag{6}
$$
Craig's reconstruction respects the Cartan splitting, with its neutral axis parallel. On the infinite fine cover the Abelian link family and each unit-cell translation of it differ by a vertex gauge rotation in the same Cartan subgroup. Indeed their link ratios have all plaquettes equal to identity, since both sets have the same constant plaquettes; these closed link ratios have a path-independent vertex primitive on the simply connected cubical cover. Translation covariance and gauge covariance of the local reconstruction imply that the scalar Cartan coefficient of its curvature is one-cell periodic. Each of its Fourier frequencies is thus $2\pi l$, $l\in\mathbb Z^4$.

The harmonic curvature is that of the sampled fundamental line, namely $2\pi i\operatorname{diag}(1,-1)B_0^{-2}(dx^1\wedge dx^2+dx^3\wedge dx^4)$ in fine-cell coordinates (equivalently its adjoint image). Its periods follow from the Cartan-equivariant polar sampling isometry over the base torus: on each charged line this identifies its first Chern class with that of the smooth sampled line, and the full torus is its cover. Here $dx^\mu$ are the Euclidean coordinate covectors. Cartan transport acts trivially on the neutral axis; the native covariant convolution on this curvature reduces to ordinary convolution. For every nonzero frequency $k$, closedness gives $dd^*F(k)=|k|^2 F(k)$, hence the curvature shift multiplies $F(k)$ by $1-|k|^2K(k)=w(k)$. The [actual native filter](../../../../gauge_block.md) has $w(0)=1$ and $w(2\pi l)=0$ at every nonzero reciprocal image, from its unit-cell sinc factor and periodic scalar kernel. The shifted curvature is consequently exactly the displayed self-dual harmonic curvature. The compact plaquette variable is constant in each active plane, and every ordered transport fixes it. Its scalar convolution vanishes since $L_s(0)=0$, including every corner choice. Equality in the native Hodge bound proves (6).

Fix the tiled center in the same Haar forest used for (3). Put each independent free link in a Haar ball of radius $c g$ about its value at that center. The whole product has Haar mass at least $(cg)^{d_b}$. All elementary plaquette distances vary by at most $4cg$ along the coordinatewise geodesics: the fixed forest links and final links at identity do not move. There is a uniform fine admissibility margin for every allowed sufficiently large $B_0$. The index stays equal to $q_*$ along the complete geodesic. By (6) and the Hodge lower bound the first derivative of $S_g$ vanishes at $U_*$. The absolute row sums of its link Hessian are bounded uniformly along the product: overlapping regulator stencils have a uniform bound by smoothness at the fixed admissibility margin, and separated derivatives obey $Ce^{-c d(e,e')}$ from the [original transport-kernel derivative estimate](../extraction/sparse_native_holonomy_comparison.md). The second derivative along the simultaneous link geodesic therefore has absolute value at most $CVg^2$. Integration twice gives $S_g\le8\pi^2q_*+CVg^2$ on this product. Using the lower lifted weight and upper true denominator yields
$$
 \mathcal E_N(\{q_*\})\ge
             g^{12}\exp[-8\pi^2q_*/g^2-CV].                           \tag{7}
$$
For $B_0^4g^2\to0$, $Vg^2/q_*\to0$. Equations (1) and (7), with inclusion of the exact sector in its absolute tail, prove (2).
