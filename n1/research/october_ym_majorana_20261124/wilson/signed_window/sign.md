# Negative Wilson mass on a physical refinement sequence

Use the ordinary antiperiodic thermal Wilson–Majorana integral, positive spatial links with periodic gauge boundary conditions, lattice inverse coupling $\beta=4/g^2$ and normalized product Haar measure. Write $V$ for the number of fine sites. The fine Wilson energy is $E=\sum_{p\;{\rm plaquettes}}(1-\operatorname{tr}_{\bf2}U_p/2)$. The normalized charge Pfaffian at bare mass $m$ is $P_m=\operatorname{Pf}(CD_W(m))/\operatorname{Pf}C$ with the original positive-mass orientation. Its signed physical partition is $Z_m=\int e^{-\beta E}P_m\,dH$. Let $H_0=(D_W(0)+D_W(0)^\dagger)/2$. Its quadratic form is half the sum of squared covariant nearest-neighbor differences, including the temporal spin sign.

Fix $n=49$ and put
$$
 D(\beta)=16\pi n(2\pi n)^{n-1}e^{1/8}(1+6\beta),\qquad
 d_0=\min\left\{2^{-22},\ \frac{(2^{-128}/6)^{1/5}}{2304D(\beta)}\right\},\qquad
 L=\left\lfloor\frac1{64\sqrt{d_0}}\right\rfloor .
$$
Take all fine periods at least $2L$, so $L\ge32$. For the bare interval $-d_0/2\le m\le0$, the exceptional weight used below is at most $\varepsilon=V2^{-2L^4}$. The estimates for a signed partition ratio use $\varepsilon<1/2$.

## Local plaquette test under absolute source weights

For $2k$ arbitrary fixed fine spin-color rows let $P_{m,2k}(U)$ denote the alternating tensor of **unnormalized** original fine Berezin coefficients, evaluated using the same normalization as $P_m$. Let $F_k(U)$ be the supremum of the absolute coefficient over $2k$ complex unit rows. For $k=0$ this is $|P_m|$. If its integral vanishes the coefficient vanishes. Otherwise use temporarily the probability density proportional to $e^{-\beta E} F_k$. No inverse is used in its definition, including at singular matrices.

At fixed exterior, regard the tensor as a function of one fine link. On any quaternion great circle its coefficients have trigonometric degree at most 24. Each entry of the adjoint link has degree two, and each varied bilinear uses the two endpoints. At most twelve such entries can occur in any original Berezin coefficient because the two endpoints together have 24 Grassmann coordinates. Inserting arbitrary fixed rows does not enlarge this bound. The exact one-link Wilson factor is a constant times $e^{t\langle q,U\rangle}$ for a unit quaternion $q$ and $0\le t\le6\beta$, since the edge belongs to six plaquettes, each contributing one unit quaternion staple. Inverse-oriented words give the same real-linear form.

For any fixed unit color vector, the conditional density of its image under the link's adjoint rotation is bounded by $D(\beta)$ relative to uniform sphere measure. To see that the [three-leaf quotient bound](../depth_two/three_leaf_review.md) applies here, choose a radial geodesic about any link $U_*$, multiply the tensor by $z^{24}$, $z=e^{iu}$, and interpolate the resulting degree-48 polynomial at 49 unit-circle points. Applying the norm after interpolation gives the same triangle inequality for $F_k$ as for a nonnegative scalar factor. The evaluation points on each subinterval can be chosen where the norm is at most its interval mean. On half the horizontal axes at $U_*$ the kernel exponent falls by at most $tu^2/2$; take $u\le[2\sqrt{1+t}]^{-1}$. The radial sphere density is $\sin(2u)du$, and fiber integration gives exactly the bound in that proof. This also applies to an inverse-oriented varied link, by inversion and Haar invariance. The bound holds conditionally on fixed exterior and for fixed endpoint rotations. It is independent of all row choices, $k$, mass and volume. No pointwise sign of a conditional Pfaffian is assumed.

At an interior vertex of a rectangular box take the six elementary forward plaquettes based there. Each has a distinct private edge: for directions $\mu<\nu$, use the edge from $x+\hat\mu$ in direction $\nu$. It belongs to none of the other five words. Let $s_x$ be the smallest singular value of the vertical stack of the six real matrices $R_p-I$, where $R_p=\operatorname{Ad} U_p$. On $s_x\le h$, a real unit vector $v$ has $|(R_p-I)v|\le h$ for every plaquette. Choose a plaquette $j$ with maximal $a_j=\|R_j-I\|$. If $a_j>0$, let $n_j$ be its unit axis, with sign chosen closest to $v$. From $|(R_j-I)v|=a_j\sqrt{1-(n_j\cdot v)^2}$ one gets $|v-n_j|\le\sqrt2 h/a_j$. Therefore
$$
 |(R_i-I)n_j|\le(1+\sqrt2)h\le3h\qquad(i\ne j).
$$
Both axis signs give the same test. If all six rotations are identity the same necessary tests hold with any fixed axis. Take a union over the six choices of $j$, condition on its edge and the other exterior links, then use the one-edge quotient bounds on the five remaining private edges. Each target is a spherical cap of chord radius $3h$ and normalized area at most $9h^2/4$. Successive conditioning is valid because each tested word uses only its own varied edge once the shared exterior is fixed. For $h^2=1024d_0$ this proves
$$
 \mathbb P_{F_k}\{s_x\le h\mid\text{outside the six private edges}\}
 \le 6[2304D(\beta)d_0]^5\le 2^{-128}.
$$
This union bound conditions on the value of the designated rotation; dropping the maximality restriction in each resulting upper bound leaves five local cap tests. For any set of vertices whose forward unit cubes are disjoint, the same argument multiplies these bounds by the tower property without independence of the physical links.

## From a low mode to many local events

Partition every period into intervals with lengths between $L$ and $2L$; do so by taking $\lfloor N/L\rfloor$ intervals and distributing the remainder. Remove covariant edges between the resulting boxes. All removed terms are nonnegative in $H_0$. If its lowest eigenvalue is at most $d_0$, there is a box of volume $v_B$ and a spin-color vector $\psi$ of squared norm one on that box such that its internal sum of squared differences is at most $2d_0$. The scalar function $f_x=|\psi_x|$ has squared differences bounded by the covariant ones. Its variance around its box average $\bar f$ obeys
$$
 \sum_{x\in B\;{\rm sites}}|f_x-\bar f|^2\le 2L^2d_0\le1/2048 .
$$
Indeed the Neumann path of length $n'$ has first nonconstant eigenvalue $4\sin^2(\pi/(2n'))\ge4/(n')^2$, and the rectangular graph has the smallest such eigenvalue among its four factors. Since $\sqrt{v_B}\bar f\ge\sqrt{1-1/2048}>3/4$, at most $v_B/128$ sites have $f_x<1/(2\sqrt{v_B})$.

At each site with all six forward plaquettes in the box telescope the transported spinor around each plaquette. The squared sum costs a factor four per plaquette and each internal edge belongs to at most six chosen plaquettes. Consequently
$$
 \sum_{x\;{\rm interior}}s_x^2 f_x^2\le 24\sum_{e\;{\rm internal}}|\nabla_e\psi|^2\le48d_0.
$$
A spin boundary sign cancels around a contractible plaquette. The real color inequality extends to every complex spin component. At most $3v_B/16$ sites with $f_x\ge1/(2\sqrt{v_B})$ can have $s_x>h$, and the interior fraction is at least $(31/32)^4>7/8$. Hence at least half of the box sites satisfy the local bad event.

There are sixteen coordinate parity classes in a box. In one such class at least $v_B/32$ vertices must be bad. Forward unit cubes of different vertices of this class have no common links. Summing over the sixteen classes and at most $2^{v_B}$ subsets per class gives
$$
 \mathbb P_{F_k}\{\text{this box has a mode of energy at most }d_0\}
 \le16\,2^{v_B}(2^{-128})^{v_B/32}\le2^{-2v_B}.
$$
There are at most $V$ boxes. In particular for **every** $k$ the exceptional event $\lambda_{\min}(H_0)\le d_0$ has probability at most $\varepsilon$ in the corresponding normalized $F_k$ law. The local probability statement and the box estimate also hold when $\varepsilon\ge1/2$; the following partition comparison uses its stated smaller-volume regime.

## Signed normalization and actual source coefficients

On the good event $H_0>d_0I$, the real part of $D_W(m')$ is positive throughout $m\le m'\le0$. Continuity from large positive mass gives $P_m>0$ there. For the absolute vacuum weight the probability of negative sign is at most $\varepsilon$. It follows that
$$
 1\le\frac{\int e^{-\beta E}|P_m|\,dH}{Z_m}\le(1-2\varepsilon)^{-1}.
$$
On the same good event $\|D_W(m)^{-1}\|\le2/d_0$. The alternating $2k$-source tensor there is $P_m$ times the Pfaffian of the covariance compressed to the rows, including the original unitary charge matrix. For orthonormal rows the compressed skew matrix has operator norm at most $2/d_0$; its determinant then bounds the absolute Pfaffian by $(2/d_0)^k$. For arbitrary unit rows, orthonormalizing their span multiplies the alternating value by a determinant of absolute value at most one by the Gram bound. Dependent rows give zero. Thus $F_k\le |P_m|(2/d_0)^k$ on the good event. Since the good set carries at least $1-\varepsilon$ of its **own** $F_k$ integral,
$$
 \frac{\int e^{-\beta E}F_k\,dH}{Z_m}
 \le\frac{(2/d_0)^k}{(1-\varepsilon)(1-2\varepsilon)} .
$$
The argument retains all complementary minors at exact kernels, and gives the same upper bound multiplied by the product of the actual row norms for any gauge-dependent row family with those deterministic norm bounds. It can be used after integrating any normalized positive gauge transition upon taking pointwise row norms. A bounded gauge spectator multiplies the bound by its supremum.

On the fixed-period physical refinement $a=\ell/N$, $g_N^2=K/\log N$ with $\ell,K>0$, one has $d_0^{-1}\le C_K(1+\log N)$ and $L^4\ge c_K(\log N)^2$ for all sufficiently large $N$. Thus the thermal periods fit the boxes and $\varepsilon\le N^4 2^{-2c_K(\log N)^2}$ tends to zero. The original hierarchical physical row of resolution $R$ has squared norm $a/R^4$ by its coisometric normalization. Each fixed positive source degree $2k$ of this family therefore has an absolute bound tending to zero at least as fast as $[a(1+\log N)]^k$ with its fixed resolutions. The interval reaches strictly negative masses of order $1/\log N$. Identifying or enclosing the interacting critical mass in that explicit interval, and physical renormalization of unbounded composite rows, remain separate requirements.
