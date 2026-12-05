# A local Wilson-action bound for the full thermal overlap index

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, C14/C15. Input main 08c8cc5dd2020acc178aabc9aa1cbc96610d812e. Human operator Li Botao. Derivation by OpenAI Codex with independent internal AI reviews. We use the original untwisted periodic fundamental gauge field and the flat antiperiodic temporal spin line. On the support of the original gauge weight every fundamental plaquette chord is at most $1/120$. We count each unoriented plaquette once in the Wilson energy $E=S_W/4$. [Gauge weight and collar](gauge_weight.md)

On the admitted torus $N=32\cdot3^j$, let $\nu=-\operatorname{Tr}\operatorname{sign}(H)/2$ be the actual adjoint overlap index. Then

$$
 E\ \ge\ \frac{9\pi^2}{5}\frac{|\nu|}{4}.
 \tag{1}
$$

There is also a local statement. For a unit four-cube $K$ in fine lattice units let $E_K$ be one quarter of the sum of the 24 Wilson deficits $1-\operatorname{Tr}(U_p)/2$ on its square faces. Each face belongs to four cubes. The construction below gives a gauge-invariant real number $q_K$ determined by the edges of $K$ alone, with
$$
 2\pi^2 |q_K|\le \frac{10}{9} E_K,\qquad
 \left|\sum_{\substack{K\\\mathrm{unit\ four\!-\!cubes}}}q_K\right|
 =\frac{|\nu|}{4}.                                                     \tag{2}
$$
The sign relating the sum to $\nu$ is fixed by the spin grading for every field. The construction uses one fixed order of the four axes throughout.

## Extending one lattice direction

At a site of the remaining discrete lattice there is an $SU(2)$ bundle with connection on the torus of the already extended directions. Each remaining edge is a smooth determinant-one unitary isomorphism between its endpoint bundles over that torus. Use the link convention that $U$ maps the right endpoint into the left frame. Initially these are the original fundamental links. On a positive unit slab in the next direction $t$, pull back the upper slice to the lower frame by its longitudinal links, at both endpoints of each transverse edge. Use the product of the lower bundle with the interval and zero longitudinal connection component in this frame. Glue its upper end to the next slab by the given isomorphism. On a transverse continuous direction $i$ use the affine connection $A_i(s)=A_i^0+s B_i$, where $B_i=A_i^1-A_i^0$ uses the pulled-back upper connection. On a transverse discrete edge set
$$
 U(s)=e^{sX}U_0,\qquad X=\log(U_1 U_0^{-1}),\qquad
 \|X\|=h(\|1-U_1U_0^{-1}\|),\quad h(d)=2\arcsin(d/2).
$$
Here and below unqualified matrix norms are fundamental operator norms. The relative matrix is in the principal logarithm chart by the induction below. Both interpolations are equivariant under changes of endpoint frames. For the longitudinal coordinate $0\le u\le1$ use $s=\xi(u)$, with $\xi(0)=0$, $\xi(1-u)=1-\xi(u)$, $0\le\xi'\le1001/1000$, and $\xi$ constant near either endpoint. To obtain it, integrate a symmetric smooth cutoff between zero and one, supported in $(0,1)$ with integral greater than $1000/1001$, then divide by that integral. Thus the bundle, connections and remaining transport maps glue smoothly, including across the periodic seam. They restrict at the old slices to the original transverse data and transport along the new unit interval equals the old longitudinal link. Induction preserves every original edge holonomy exactly. Restriction to a closed unit cube uses only its own edges, with identifications on shared faces; smooth derivatives there come from the constructed restrictions.

For a pair of directions $i,j$ of the coordinate frame let its magnitude $f_{ij}$ be the plaquette chord $\|1-U_p\|$ when both are discrete, the norm of $(\nabla_i U_j)U_j^{-1}$ when $i$ is continuous and $j$ is discrete (exchange the names when necessary), and $\|F_{ij}\|$ when both are continuous. The covariant derivative of a link uses its two endpoint connections. Write $D$ for the incoming maximum over all six magnitudes. Along the new direction the outgoing mixed or continuous curvature magnitudes are $\xi'\|X\|$ or $\xi'\|B_i\|$, respectively. The incoming longitudinal quantities are respectively the plaquette chord or $\|B_i\|$ by the connection pullback formula. For $0\le d\le1/100$, integration of $h'(d)=(1-d^2/4)^{-1/2}$ gives $h(d)\le1.00002d$. The outgoing longitudinal factor is at most $1.003$.

## The three transverse estimates

Take a pair transverse to $t$. Denote its two incoming endpoint magnitudes by $f_0,f_1$. Its four side magnitudes are those of the $t,i$ pair at both $j$ endpoints and the $t,j$ pair at both $i$ endpoints. For a continuous transverse coordinate its two endpoints in this prescription are both the current point. Thus for a mixed face with continuous direction $i$ the four entries are $\|B_l\|,\|B_r\|$ at the two ends of $U_0$, and two copies of the incoming chord for $X$. For a continuous face they are two copies each of $\|B_i\|,\|B_j\|$.

For a discrete transverse plaquette $P(s)$, differentiating its four signed unitary factors twice bounds $\|P''(s)\|$ by the square of the sum of their four speeds $\|X_e\|$. Inverting an oriented edge preserves its speed and second derivative bound. The Dirichlet Green kernel on the unit interval has integral $s(1-s)/2$. The error of $P(s)$ about its affine endpoint interpolation therefore has norm at most
$$
 \tfrac12s(1-s)
 \left(\sum_{\substack{e\\\mathrm{four\ face\ edges}}}\|X_e\|\right)^2
 \le 2(1.00002)^2 D s(1-s)
     \sum_{\substack{e\\\mathrm{four\ sides}}} f_e .
$$
Apply the triangle inequality to $1-P(s)$. For a continuous face,
$F_{ij}(s)=(1-s)F_{ij}(0)+sF_{ij}(1)-s(1-s)[B_i,B_j]$.
The last term costs at most $2s(1-s)\|B_i\|\|B_j\|$.

For a mixed transverse face, write $C(s)=(\nabla_i^{A(s)}U(s))U(s)^{-1}$, transport the right connection difference into the left frame by $U_0$ and denote it by $B_r$. Write $B_l$ for the left difference, $Y=\nabla_i^{A^0_l}X$ for the adjoint covariant derivative and $J_s=\int_0^s\operatorname{Ad}_{e^{vX}}\,dv$. Differentiation of the exponential under the integral gives
$$
 C(s)=J_sY+\operatorname{Ad}_{e^{sX}}C(0)+sB_l-s\operatorname{Ad}_{e^{sX}}B_r .
$$
Conjugation on $\mathfrak{su}(2)$ is a Euclidean rotation of angle $2s\|X\|$, with Euclidean length the fundamental operator norm. Thus $J_1$ has axial singular value one and transverse singular values $\sin\|X\|/\|X\|$, with value one at zero. The endpoint equation gives
$$
 \|Y\|\le1.001(f_0+f_1+\|B_l\|+\|B_r\|).
$$
Indeed $\sin v\ge v-v^3/6$ and $v\le1.00002/100$. The difference $J_s-sJ_1$ is $s(1-s)$ times the difference of the mean rotations on $[0,s]$ and $[s,1]$. Integrating their Lipschitz bound $2\|X\||v-w|$ gives $\|J_s-sJ_1\|\le s(1-s)\|X\|$, since the difference of the two mean coordinates is $1/2$. The second derivative of the rotated $C(0)$ has norm at most $4\|X\|^2 f_0$. Subtracting the affine interpolation of the endpoint formula gives an error of norm at most
$$
 s(1-s)\big(\|X\|\|Y\|+2\|X\|^2f_0+2\|X\|\|B_r\|\big).
$$
In all three cases the outgoing magnitude is at most $(1-s)f_0+sf_1$ plus
$$
 D s(1-s)\left[1.03(f_0+f_1)+3.02
       \sum_{\substack{e\\\mathrm{four\ sides}}} f_e\right].          \tag{3}
$$
For the mixed estimate the coefficient of $f_0$ is bounded by $1.00002\cdot1.001+2(1.00002)^2/100<1.03$, and that of $\|B_r\|$ by $1.00002(1.001+2)<3.02$. The other two estimates obey (3) directly.

## Cell energy and maximum curvature

On $K$ integrate each squared magnitude over the continuous coordinates and average over the two corner choices of every discrete coordinate complementary to its pair. The two directions in the pair use their unique edge interval when discrete. Sum over the unordered pairs. One half of this squared norm initially equals $E_K$ because $1-\operatorname{Tr}(U_p)/2=\|1-U_p\|^2/2$. In a given step let $T,L$ be the square roots of the transverse and longitudinal sums, respectively. For the convex transverse part Jensen gives an outgoing norm at most $T$, since $\int_0^1 \xi(u)\,du=1/2$. The pair of endpoint magnitudes added together has norm at most $2T$ under the same cell averages.

The sum of the four longitudinal side magnitudes in (3) has norm at most $4L$. In fact squaring the sum costs a factor four times the sum of its four squares. For each longitudinal orientation there are two choices of its other transverse coordinate. Summing both endpoint squares for each choice gives twice that orientation's incoming average: a discrete endpoint has counting weight $1/2$ in the incoming average, and a continuous endpoint is repeated twice at the same coordinate. Integration and the remaining corner averages consequently give a further factor four on the squared norm. This proves the bound cell by cell, including boundary cells. Each incoming norm in (3) is independent of the new coordinate $u$. Since $|\xi(u)-u|\le.001$ by the derivative bound at both ends,
$$
 \|\xi(1-\xi)\|_{L^2(du)}
 \le \|u(1-u)\|_{L^2(du)}+.001
 =1/\sqrt{30}+.001 < .184 .
$$
Use primes for outgoing norms. The separate inequalities are
$$
 T'\le (1+.37904D)T+2.22272D L,\qquad L'\le1.003L.                  \tag{4}
$$
For the supremum, the transverse bound is $D+3.535D^2$ and the longitudinal bound $1.003D$. Starting at $1/120$, successive **incoming** upper bounds for the four steps are $.008334,.008580,.008841,.009118$. The final supremum is below $.01$. All decimals here are terminating rationals. For each of the four incoming bounds let $a=1+.37904D,\ b=2.22272D,\ c=1.003$. The squared norm of the triangular map in (4) is at most the larger row sum of its Gram matrix, namely $\max(a^2+ab,b^2+c^2+ab)$. The four bounds in order are $1.0250,1.0257,1.0265,1.0274$. Their product is $4435092962157/4000000000000<10/9$. This proves on each $K$ that
$$
 \tfrac14\int_K-\operatorname{Tr}(F\wedge *F)\le(10/9) E_K .
$$
Here $F$ is the curvature of the final smooth connection, the star is for the original flat cubical metric, and $-\operatorname{Tr}(F_{ij}^2)=2\|F_{ij}\|^2$. Resolve the two-form into its self-dual and anti-self-dual parts to obtain the first bound in (2) for $q_K=(8\pi^2)^{-1}\int_K\operatorname{Tr}(F\wedge F)$. The sum of these integrals is the second Chern number in the indicated sign convention.

## Identify the integer on the original field

Apply the November mass-one Wilson polynomial to exact transports of this **one** fixed connection. The signed shifts include the flat spin line. For the representation on adjoint colour, $\|\operatorname{ad}(F_{ij})\|\le2\|F_{ij}\|<1/50$. For a coordinate rectangle of side lengths $h_i,h_j\le1$, differentiate its holonomy under a sweep of one side: the derivative is the side integral of curvature conjugated by unitary transports. Integration of its norm bounds the represented chord from identity by $h_i h_j/50$. This controls every rectangular intermediate mesh and either orientation. The spin-line holonomy of contractible rectangles is one. [November WilsonFrame.H and WilsonFrame.gap, source lines 37–48 and 199–215](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L199-L215)

Trisect all edges parallel to one axis. Use parallel translation along the parent edge to identify its first two new site frames with the old one. The longitudinal shift is then a three-cycle of child slots times the diagonal tuple of the old shift and two identities, in the slot order of [Yuan v1, §4.3](https://arxiv.org/html/2612.01398v1#S4.SS3). The seam sign is on the wrapping child. Copy the old transverse shifts on all slots. Each exact transverse shift differs from its copy by a rectangle of width at most two thirds of the parent length, hence by at most $2/(3\cdot50)$ in norm. The dimensionless Hermitian Wilson stencil has two terms of coefficient norm at most one per changed transverse direction. The exact-to-copy matrix perturbation therefore has norm at most $4/50$. The copied shifts have all signed pair commutators of norm $\le1/50$, including after replacing the cycle by any child-slot rotation: that rotation commutes with all copied transverse shifts. The donor gap gives smallest singular value at least $\sqrt{1-30/50}>4/50$. Straight interpolation to the copy and rotation of the three-cycle within $SO(3)$ to $\operatorname{diag}(1,-1,-1)$ preserve the sign trace. The physical old kernel occupies the first slot. On each remaining slot the longitudinal shift is minus identity and the kernel deforms as $\mathrm{chir}(1+vW_\perp)$, $1\ge v\ge0$, with $W_\perp$ the sum of the three transverse Wilson increments. The real part of $W_\perp$ is positive semidefinite, so the path has gap at least one and sign trace zero at either end. [Copied-shift proof](nonabelian_center_index.md)

The signed Wilson index is therefore identical at every directional trisection. After complete rounds one obtains arbitrarily fine isotropic exact discretizations. The smooth-index theorem of Aoki–Fukaya–Furuta–Matsuo–Onogi–Yamaguchi and the mass homotopy in the [pinned smooth comparison](smooth_index_bridge.md) identify this integer with the continuum adjoint Dirac index up to the fixed grading sign. The overall scale $N$ is fixed during that comparison. The flat tangent torus and flat thermal line contribute no degree-four terms. If the fundamental Chern roots are $x,-x$, the complex adjoint roots are $2x,0,-2x$, so its degree-four Chern character is $4x^2=-4c_2$. This proves the second assertion of (2) with a common sign, hence (1).

For the positive chiral source coefficient of absolute index $4k$ the ordered weak-coupling lower activation energy is now $9\pi^2 k/5$. The smooth upper construction gives $2\pi^2 k$. At $\beta=3\log N/\pi^2$ the scalar factor $N^{4k}\exp[-(9\pi^2/5)\beta k]$ equals $N^{-7k/5}$. Comparison of the physical source integral to the full massless vacuum still requires control of fluctuations. [Ordered exponent and positive trials](chiral_activation_energy.md)
