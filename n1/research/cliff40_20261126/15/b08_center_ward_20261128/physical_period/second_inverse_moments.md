# Untruncated second-lift inverse moments at nonnegative bare mass

Issue 149, Wilson–Majorana B08/C15, input `3f18b2a`. Li Botao, human operator; OpenAI Codex, derivation and independent calculation (transfer_review). On compatible fine periods $9\mid N$ let $U$ be any fine field, $V$ the actual outgoing October connection, and $m\ge0$ the bare Wilson mass. Fix $J$, a choice of cutoffs with the closed uniqueness margin and $z=4\kappa\log N$ for a fixed positive penalty. For every real $s>0$ there is a constant $C_s$ such that for all sufficiently large $N$
$$
 \mathbb E\!\left[\sup_{m\ge0}\|L_2(m;U,V)^{-1}\|^s\mid U\right]\le C_s.
$$
The original gauge transition integrates every outgoing configuration. At zero bare mass the support includes pairs with a singular second lift. [Source obstruction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/167) · [Independent determinant calculation and tail proof](../reviews/two_endpoint_inverse_moments.md)

**The cell determinant.** On each fine nine-cell let $T_i$ transport from the center to intermediate site $i$ on the embedded fine lattice along a fixed monotone fine path. Let $S$ be the $3\times3$ real matrix obtained by averaging $\operatorname{Ad}(V_{0i})T_i$ over its 81 intermediate sites, with the original average over shortest intermediate paths from $i$ back to the center. Then $\|S\|\le1$. With $d$ the square root of twice the internal fine Wilson energy, $B$ the local first residual norm and $Z$ the norm of the actual second row, the embedded spinor differs from $T_i x(0)$ by at most $4d$ and the first row differs from nine times that spinor by at most $18d$. Consequently
$$
 \|Sx(0)\|\le\sqrt3 Z/81+B/81+6d .
$$
Two intermediate gauge rotations at opposite depth-one endpoints change only two terms of $81S$. With auxiliary Haar variables they give $81S=D+R+T$ with independent Haar rotations $R,T$ in the comparison law. The true conditional density of the two rotations relative to Haar is at most $C(1+z)^3$ since the two distinct sets of seven incident edges supply linear tilts on the unit quaternions. For each fixed real matrix $D$ the determinant means over independent and identical rotations respectively equal $\det D+2$ and $\det D+8$. Its absolute maximum is therefore at least three. The determinant is affine in each rotation separately, since the cofactor of a rotation equals that rotation. Homogenizing gives a degree-four polynomial in the eight quaternion coordinates. Interpolation at five points on rays from a point of absolute value at least three proves the bound below, uniformly in $D$ and the fine data. Here $\sigma_{\min}$ is the smallest singular value in the Euclidean colour norm.
$$
 \Pr[\sigma_{\min}(S)<t\mid U,\mathrm{tag}]\le C(1+z)^3t^{1/4},\quad 0<t\le1 .
$$
[Haar disintegration and five-point inequality](../reviews/two_endpoint_inverse_moments.md)

**Integration down to zero.** Group the cells in rectangles of $A$ to $2A$ final sites per side. If every rectangle contains a cell with $\sigma_{\min}(S)\ge t$, propagation from its center bounds the entire massless joint form below by $c_A t^2$ times the joint squared norm. This event is independent of $m$. The nonnegative mass term and the original Schur substitution give the same lower bound for every $\operatorname{Re}L_2(m)$. At fixed tag the cell tests use disjoint noise edges. Thus for $0<u\le c_A$ the probability of a massless joint lower coefficient below $u$ is at most
$$
 N^4\left[C(1+z)^3(u/c_A)^{1/8}\right]^{A^4}.
$$
For $u\le1/N$ integrate this bound against $s u^{-s-1}\,du$ with $A^4/8>4+s$. The result tends to zero. From $1/N$ to the positive constant of the [sampled gap theorem](sampled_second_lift.md), use its bound $N^{-p}$ with $p>s$. Above that constant the tail integral is bounded independently of $N$. This proves the displayed inverse moments, including the supremum over masses.

**Arbitrary predictor and convolution order.** A weaker estimate holds on every fine input for *every* original tag law and any $z\ge0$, without a branch regularity hypothesis. Increase the absolute constant in the cell probability bound to $C\ge1$ and take $t_0=[2C(1+z)^3]^{-4}$. Choose the smallest integer $A$ with $A^4\ge 5\log_2 N+8s+4$ and use the preceding rectangular partition. Let $Y$ be the maximum over rectangles of the reciprocal of the largest cell singular value in that rectangle. For $v\ge1$,
$$
 \Pr[Y>v/t_0\mid U]\le N^4[2^{-1}v^{-1/4}]^{A^4},\qquad
 \mathbb E[Y^{2s}\mid U]\le C_s t_0^{-2s}.
$$
At the selected cell in a rectangle the root estimate bounds $\|x(0)\|$ by $Y(\sqrt3 Z/81+B/81+6d)$. Propagate along a monotone path of length at most $72A$ to every fine site in the rectangle, using its whole internal energy for $d$. Its fine norm is at most $(18A)^2(\|x(0)\|+\sqrt{72A}\,d)$, and the intermediate norm times $\sqrt3$ is at most this plus $B$. Squaring, then summing over disjoint rectangles, bounds the reciprocal of the massless joint lower coefficient by $C[A^4Y^2+A^5]$. The Schur substitution and the preceding moment integral give
$$
 \mathbb E\!\left[\sup_{m\ge0}\|L_2(m)^{-1}\|^s\mid U\right]
 \le C_s\left[(1+\log N)^s(1+z)^{24s}+(1+\log N)^{5s/4}\right].
$$
For the source's opaque kernel at physical stiffness this costs at most $C_{s,\kappa}(1+\log N)^{25s}$ for each fixed fine field, even when the patch order varies. In this calculation only the two adjacent factor-three fermion blocks and the tagged outgoing noise law enter.

For fixed order, the original opaque kernel also has a cutoff-independent inverse moment *after* integrating the unpinned fine spatial links under the original nonnegative-mass bare sea. One may fix all temporal links and spatial links on any fixed number of clover slices. The [conditional fine-plaquette bound](../reviews/sampled_superbox_gap.md) supplies the fixed-threshold $N^{-p}$ term in these units, and the determinant bound is already uniform before this integration. The conclusion at negative mass on the kinetic-good fine sector follows instead from its deterministic fine Wilson margin. [Fine-sector inverse estimate](sampled_second_lift.md)

**The clamped two-step signed sea at negative mass.** Clamp the terminal fermion to zero and integrate its gauge field. Write $\mathcal L(m)$ for the joint fine/intermediate precision before elimination, $F_0$ for its absolute Pfaffian in the original charge normalization, and $F_j$ for the comass of its undivided alternating $2j$-row complementary Pfaffian. Use the same small cutoffs or closed uniqueness margin. For each $p>0$ take the rectangles and positive massless joint floor $g$ of the sampled proof with the source-weighted tail. The event that every rectangle contains a passing cell depends only on the fine field, tags and noises. Its complement has relative mass at most $\epsilon=N^{-p}$ under *each* raw weight $F_j$, uniformly in $U$, the bare mass and the allowed order. Indeed each tensor entry has degree at most 24 in any one outgoing quaternion. The cap comparison for these polynomials bounds the probability of an outgoing chord exceeding its fixed tolerance by $C(1+z)^{51/2}e^{-z\delta^2/2}$ conditionally on the remaining links. Successive conditioning on disjoint cells and the rectangle union bound yield the claimed $\epsilon$ after increasing the fixed rectangle size. [Conditional weighted probabilities and polynomial degree](../reviews/joint_pfaffian_inverse_moments.md)

On the passing event, $m\ge-g/2$ implies $\operatorname{Re}\mathcal L(m)\ge(g/2)I$. The real oriented Pfaffian is positive there by continuation through accretive charge-compatible matrices to the identity. On this event the inverse skew form compressed to any orthonormal set of $2j$ source rows has Pfaffian at most $(2/g)^j$ in modulus by its determinant. Consequently $F_j\le(2/g)^j F_0$. Let $Z(U,m)$ be the signed clamped vacuum with the raw original tag and outgoing probability integrated at this fine field. For $\epsilon<1/2$ this gives
$$
 Z(U,m)\ge(1-2\epsilon)\int F_0>0,\qquad
 \frac{\int F_j}{Z(U,m)}\le\frac{(2/g)^j}{(1-\epsilon)(1-2\epsilon)} .
$$
The integrals here use the original forward October law. The good configurations have positive measure at every $U$, and the joint Pfaffian is nonzero on them. Its zero locus has product Haar measure zero because it is a nonzero real analytic function on the connected finite product of $SU(2)$ groups. The two-row raw comass equals $F_0\|\mathcal L(m)^{-1}\|$ off that locus, and $L_2^{-1}$ is the intermediate compression of the joint inverse. In particular on the *full* absolute clamped sea
$$
 \frac{\int F_0\|L_2^{-1}\|}{\int F_0}\le\frac{2}{g(1-\epsilon)} .
$$
These bounds include $m=-12/(25\beta)$ eventually at each fine input. They persist after integrating against any nonnegative fine-field weight, using its corresponding clamped vacuum in the denominator. This clamped normalization differs from the integrated terminal-fermion normalization used by the physical Ward currents. For the latter, the complementary-Pfaffian expansion on the joint exceptional set contributes at most $C_j\beta^j e^{-c\beta^2}N^{-p}$ per fixed source coefficient in original signed bare units. [Bare-source and clamped normalization calculation](../reviews/negative_mass_source_transfer.md)
