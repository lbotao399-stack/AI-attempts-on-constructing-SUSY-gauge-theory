# A uniform massless native vacuum lower bound at arbitrary terminal links

Li Botao, human operator; OpenAI Codex, native calculation. For either fundamental-admissible native action on the $N^4$ periodic torus, write $Z_0(g;U_c)$ for the actual massless vacuum obtained by fixing every ordered coarse link product to $U_c$ at spacing $b=3^j\mid N$ and integrating all fermions and fine fiber Haar variables. Write $V=N^4$, $d_b=9(V-(N/b)^4)$. There are regulator constants $A,C,c,g_0>0$ such that for all $0<g\le g_0$ and every sufficiently large $N$, if $b\ge A N^{1/4}$, then for **every** prescribed terminal link field,
$$
              Z_0(g;U_c)\ge (cg)^{d_b}N^{-60}
                              \exp[-C V/(b^5g^2)-C V/(N^2g^2)].       \tag{1}
$$
On $g^2=K/\log N$ both excess exponents can be absorbed into the constant in $(cg)^{d_b}$. The proof does not presume the terminal links themselves are admissible for a coarse version of the gauge action.

More generally, suppose in some coarse vertex frames each terminal link admits an $SU(2)$ Lie logarithm of norm at most $\tau$, where $0\le\tau\le C_0$ and $C_0$ may be the group diameter. The same proof, replacing $b^{-5}$ in (1) by $\tau^2 b^{-5}$, holds whenever
$$
              C(\tau/b+N^{-1})(1+N/b^3)\le\tfrac12,                \tag{2}
$$
with a sufficiently large fixed $C$. In particular (2) also permits fixed sufficiently large $b$ with $\tau\le c b^4/N$. Coarse vertex gauges act by Haar changes on the fiber, so no fixed frame convention for $U_c$ is needed.

**A homogeneous comparison with a controlled full site inverse.** Take every fine link in directions $1,2,3$ equal to $\exp(tT_\mu)$ with the three Pauli generators and the fourth-direction links equal to identity, where $t=c_0/N$ and $c_0>0$ is sufficiently small and fixed. For its finite site operator $D_t=2-4B_t L_t^{-1}B_t^\dagger$ the original [homogeneous massless trial](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/massless_partition_bound.md) gives
$$
       |\operatorname{Pf}(CD_t)/\operatorname{Pf}(2C)|\ge e^{-CV}N^{-6}.
$$
Indeed the nonzero site momentum inverse at zero background is bounded by $C N$ and its complementary determinant is at least $e^{-CV}$. The constant block has derivative $d(T_1,T_2,T_3,0)$ with nonzero determinant. The perturbation is small relative to the complementary inverse when $c_0$ is small. Integer translation invariance at the homogeneous trial preserves the twelve site constants and their orthogonal complement.

The full inverse satisfies the site-block bound, in operator norm on spin and color,
$$
                |(D_t^{-1})(x,y)|\le C(1+d(x,y))^{-3},                 \tag{3}
$$
where $d$ is periodic distance in fine cells. At the trivial background, invert only on the orthogonal complement of the constant site modes and extend this inverse by zero. Its kernel has the same bound. In the identity $D_0^{-1}=I/2+B_0\not\partial^{-1}B_0^\dagger$ use the mean-zero continuum inverse in this assertion. The sampling preserves constants, so the inverse identity applies on nonzero site momenta; removing the zero site Fourier coefficient costs $C/V$ (the sampled constant site columns are translation-periodic and their nonconstant continuum Fourier images have a bounded inverse at that momentum). On the continuum torus the mean-zero Dirac inverse is a derivative of the Laplace Green function. Heat integration on $0<t'\le N^2$ bounds its kernel by $C d^{-3}+C N^{-3}$: the nearest Euclidean image has derivative at most $C (t')^{-5/2}e^{-d^2/(C t')}$ and the other images at distance comparable to $N$ have exponentially summable Gaussian bounds. For $t'\ge N^2$ its nonzero Fourier modes sum to a derivative bound $C N^{-5}e^{-c t'/N^2}$. Smearing each endpoint by the smooth bounded-support flat averages gives $C(1+d)^{-3}$ also at coinciding sites.

The homogeneous difference $D_t-D_0$ has entries at most $C t e^{-c d(x,y)}$ by differentiating the gapped inverse and local average and summing the single-link exponential responses over the translated perturbations. Its convolution with the complement inverse can be iterated entrywise. With $h(x)=(1+d(x,0))^{-3}$, convolution with a fixed exponentially decaying kernel costs $C h$, and $h*h\le C N h$. To see the latter, each convolution point is at distance at least $d(x,y)/2$ from one endpoint, so bound that factor by $C h(x-y)$ and sum the other one, whose $\ell^1$ norm is $O(N)$. The absolute Neumann series on the nonzero site momenta is consequently bounded by $C h\sum_{j\ge0}(C N t)^j$. Translation invariance means intermediate projections may be omitted between the extended complement inverse factors. On the constant subspace the inverse has norm at most $C/t$ and constant site kernel $C/(tV)\le C N^{-3}$. This proves (3).

**Inserting prescribed fundamental products.** Each skeleton bond lies on one specified length-$b$ coarse edge. On the $b$ bonds of each such edge set the links to $\exp(b^{-1}\log U_c)$ in the common fine coordinate frames, leaving all other links at the homogeneous trial. Their ordered product is exactly the given coarse link; distinct coarse edge paths use disjoint bonds. This change relative to the homogeneous trial costs at most $C(\tau/b+N^{-1})$ per changed bond, and is confined to $4V/b^3$ bonds on the periodic lattice skeleton. The same bound holds all along their geodesic interpolation. Under (2), with $C$ chosen sufficiently large, every fine plaquette stays in a fixed strict admissibility margin. For arbitrary $U_c$ and $b\ge A N^{1/4}$, (2) holds for $A$ large and then $N$ large.

Let $M$ be multiplication on site spinors by $\exp[-\alpha d(x,\mathcal S)]$, where $\mathcal S$ is the union of these skeleton bonds and $\alpha>0$ is fixed small. For the new site matrix $D_*$,
$$
                  D_*-D_t=M E M,\qquad \|E\|\le C(\tau/b+N^{-1}).    \tag{4}
$$
Along the interpolation the first derivative with respect to bond $e$ from site $y$ to $x$ is bounded by $C e^{-c[d(x,e)+d(y,e)]}$ in fixed fine vertex frames. Indeed differentiated $\not D_f,B,B^\dagger B$ are supported in a bounded neighborhood of that link after the local polar identification of the varying fine continuum bundle, and the undifferentiated $L^{-1}$ legs have uniform exponential operator bounds between cells. The derivative of $2-4B L^{-1}B^\dagger$ has precisely these two legs or one local endpoint instead. This is the [original gapped response](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/gluino_gauge_response.md) with finite normalized site rows. Divide each endpoint by $M$ and sum the remaining exponentials over $e\in\mathcal S$ and over one site endpoint. The row and column sums are bounded by a constant independently of the bond set, proving (4).

The number of skeleton sites or bonds in any ball of radius $r\ge1$ is at most $C(r+r^4/b^3)$. For each orientation these are parallel coordinate lines on a transverse grid of spacing $b$. At most $C(1+r/b)^3$ such lines meet the ball, contributing $C r$ points apiece; use $r(1+r/b)^3\le C(r+r^4/b^3)$. This remains true after periodic wrapping for $r\le C N$. Exponential thickening gives the same bound on the sum of $M$ over a ball, up to a fixed multiplicative constant, by summing the enlarged count against the thickness tails. Summing (3) in dyadic annuli gives
$$
         \sup_x\sum_y (1+d(x,y))^{-3}M(y)\le C(1+N/b^3),\qquad
         \|M D_t^{-1}M\|\le C(1+N/b^3).
$$
For the second inequality use both row and column sums, since $M\le1$. By the finite identity $\det(I+AB)=\det(I+BA)$,
$$
  \left|\frac{\det D_*}{\det D_t}\right|
       =|\det(I+E M D_t^{-1}M)|\ge 2^{-12V}
$$
under (2). In particular the prescribed field has the actual massless normalized site Pfaffian at least $e^{-CV}N^{-6}$ with the original nonnegative orientation. This comparison keeps its complete finite determinant, including the lifted homogeneous constants.

**Original Haar integral.** In the root-preserving forest, keep the $d_b/3$ independent free links in radius-$c g$ real coordinate cubes about their trial values; the fixed last link represents precisely $U_c$. Frames on the original skeleton may be changed by this forest, even by a large rotation, without changing any plaquette energy or site determinant. On the full product cube,
$$
 S_g\le C[Vg^2+V/N^2+V\tau^2/b^5].
$$
Indeed every fine plaquette chord increases by at most $C g$ from its trial value. In the original trial frames all but $C V/b^3$ plaquettes use only the homogeneous links, whose chords are $O(1/N)$ even by the triangle inequality. The others have chords at most $C(1/N+\tau/b)$. The two-sided native plaquette comparison gives the estimate. The original admissibility boundary is avoided throughout the cube for fixed small $g_0$.

The site Pfaffian along any complex cube radius $|z|\le3$ has modulus $\le e^{CV}$ uniformly, also in a forest frame far from identity. For detail, undo the fixed forest gauge of the center before complex continuation. All center links in the trial coordinates have distance at most $C(N^{-1}+\tau/b)$ from identity. Each independently varied forest-coordinate link there is its original center value times the exponential of a fixed unitary conjugate of the free displacement. The other links return to their original fixed center values. These complex changes are within a uniform small fine-link chart about identity under (2) and small $g_0$. The [original complex site estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/massless_partition_bound.md) therefore applies directly; no complex continuation of a moving gauge rotation is needed. The center value just proved, positivity on real radii, radial interpolation, and Haar Jacobians at translated group cubes now give an integrated lower factor $(c g)^{d_b}N^{-60}$. Finally $\mathcal W(L)\ge e^{-CV}$ and the uniform gauge estimate prove (1) with its stated variant. On the logarithmic trajectory at the prescribed deep spacings, the unconditional $e^{CV}$-level normalization loss is thus sufficient to use the physical massless vacuum of each individual terminal field.

## One neighboring compensating bond and the improved depth

The lower bound (1), with its stated near-identity variant, holds already when
$$
 \sigma=\tau/b+N^{-1},\qquad A=1+N/b^3,\qquad B=1+\log(2N)/b^3,
 \qquad C(\sigma^2A+\sigma\sqrt{AB})\le\tfrac12 .                  \tag{5}
$$
Thus it holds for **all terminal fields at every $b\ge A_0 N^{1/5}$** for a fixed sufficiently large $A_0$. Here $B$ in the displayed bound is a positive scalar, distinct from the covariant site averaging map.

For each coordinate orientation $\mu$ choose a unit lattice translation perpendicular to that orientation, denoted by the unitary site shift $T_\mu$ in this paragraph. No parallel translated skeleton link is a skeleton link, because the corresponding transverse coordinate is one modulo $b$; within an orientation the translation is injective, and different orientations never specify the same link. For each forced bond $e$ in direction $\mu$ choose $Z_e$ with $\exp Z_e\,U_{t,e}=\exp(b^{-1}\log U_c)$ and $|Z_e|\le C\sigma$. Put the same left Lie displacement with opposite sign on the translated bond, and leave all other links homogeneous. This doubles the number of modified bonds at most, so the real plaquette margin, gauge-action cost and Haar trial estimates are unchanged up to constants.

Use $M$ as in (4), also absorbing the one-cell translated neighborhoods into its exponential envelope. Along the simultaneous gauge path multiplying all displacements by a scalar, the quadratic Taylor remainder of the site operator has the form $M A_{00} M$ with $\|A_{00}\|\le C\sigma^2$. To see this, two separated link derivatives have the bounded exponential chains $x,e,f,y$ and $x,f,e,y$ from the gapped inverse formula; touching derivatives have the one-anchor chain with bounded local second derivative. Divide out one exponential weight at each endpoint and sum the rest over both marked anchors, using their bounded spatial density and the exponential on each internal leg. Row and column sums are bounded. This applies uniformly on the simultaneous path. The same argument at first order bounds the contribution $J_\mu=M A_\mu M$, $\|A_\mu\|\le C\sigma$, from the original skeleton bonds of orientation $\mu$ alone, evaluated at the homogeneous trial. Translation covariance at that trial makes the first variation of the compensating bonds exactly $-T_\mu J_\mu T_\mu^{-1}$. Therefore the complete linear term is
$$
  \sum_{\mu\;\mathrm{directions}}
   \big[(I-T_\mu) M A_\mu M
       +T_\mu M A_\mu M(I-T_\mu^{-1})\big].                        \tag{6}
$$
Each term has a first difference on one of its two legs. Arbitrary color logarithms on different original bonds are permitted in the matrices $A_\mu$.

For $G_t=D_t^{-1}$ the restriction of every first-differenced leg to the exponentially weighted skeleton costs at most $CB$ in operator norm. Here are the kernel details. The trivial-background complement inverse with one first difference has entrywise bound $C(1+d)^{-4}$. At large distance this uses one additional spatial derivative of the flat Laplace heat kernel in the proof of (3), integrating the shifted difference along a unit interval. Its smeared coincident entries are bounded. On the complement use the resolvent identity with the first difference applied to the leftmost free inverse. The correction costs at most
$$
 C t\,[(1+d)^{-4}*e^{-c d}*(1+d)^{-3}](x-y)
             \le C t\log(2N)(1+d(x,y))^{-3}.
$$
For the last convolution separate the neighborhoods of radius half the endpoint distance around its endpoints, and their complement into dyadic annuli; the order-four factor has partial sums $O(\log(2N))$, the order-three factor has partial sums $O(r)$, and beyond both endpoints the product tails sum to $O((1+d)^{-3})$. Wrapped torus annuli have the same volume bounds. The constant block of $G_t$ is annihilated by the first difference. First differences on the other side are covered by translation invariance. A second-differenced leg inherits this same estimate by a bounded unit shift and triangle inequality. The order-four kernel summed on the exponentially thickened grid costs $C[1+\log(2N)/b^3]$ by the preceding grid count. The remaining term costs $C t\log(2N)(1+N/b^3)\le CB$. All these bounds persist on translating the endpoint weights by one fine cell.

For completeness, write the perturbation in the form $U\mathcal A U^\dagger$, where the finite list of zero-difference columns of $U$ consists of $M$ and $T_\mu M$, and the first-difference columns are $(I-T_\mu)M$. These are operators from copies of the site spinors. In the two groups of columns the middle coefficient obeys the block norm bounds
$$
  \|\mathcal A_{00}\|\le C\sigma^2,\qquad
  \|\mathcal A_{01}\|+\|\mathcal A_{10}\|\le C\sigma,\qquad
  \mathcal A_{11}=0 ,
$$
by (6) and the quadratic remainder. The zero-difference block of $U^\dagger G_t U$ has norm at most $CA$; every other block at most $CB$, with $B\le C A$. Let $D_s$ multiply the zero-difference column spaces by $\sqrt A$ and the first-difference spaces by $\sqrt B$. Then $\|D_s^{-1} U^\dagger G_t U D_s^{-1}\|\le C$, while $\|D_s \mathcal A D_s\|\le C(\sigma^2 A+\sigma\sqrt{AB})$. Applying the same Sylvester formula on these finitely many copies of the site space gives the determinant ratio lower bound $2^{-CV}$ under (5). Thus the full massless radial argument applies. For $b\ge A_0N^{1/5}$, $B$ is uniformly bounded for sufficiently large $N$ and $(\tau/b+N^{-1})^2(1+N/b^3)\le C(b^{-2}+N/b^5+N^{-2})$. The constant $A_0$ enforces (5) even at the group diameter.
