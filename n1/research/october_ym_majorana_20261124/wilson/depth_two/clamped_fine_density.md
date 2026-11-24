# Fine-link density with clamped final gauge links and the signed all-depth Pfaffian

Human operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. Use the complete zero-final-fermion-field, zero-original-source history after $j\ge1$ normalized Wilson–Majorana blocks. Prescribe *any* or all real final gauge links, and integrate the others with probability Haar. Keep the original Wilson weight $\exp(-\beta E)$ and the actual normalized kernel stiffnesses $t_l\ge0$, including all denominators. Write $A_j(m)=D_W(m)+2Q_{(j)}^\dagger Q_{(j)}/(3^j-1)$. The positive law used for signed masses is the actual **absolute** Pfaffian tilt $|\operatorname{Pf}(CA_j(m))/\operatorname{Pf}C|$. It equals the oriented physical weight for $m\ge0$. This extends the [existing bare positive-mass cube proof](../../../stage35_followup_20261124/sources/conditional_density_and_full_sources.md); that earlier theorem already treats arbitrary finite inverse powers by increasing the finite cube size on an appropriate cofinal family.

## A fixed-degree bound on an original link

On any great circle of a single fine $SU(2)$ link, write all other fine and intermediate links as fixed. The changed Wilson hopping terms are supported on the two endpoints' 24 spin-color rows and columns; in the skew form their entries have trigonometric degree at most two. The change of the physical forest acts on $Q_1$ in one block and consequently on exactly one possible final 12-coordinate block row of $Q_{(j)}$. Its **whole** skew pullback has rank at most twelve and entries of degree at most four including the repeated hierarchical factors. Collect all other contributions in a matrix independent of the chosen fine link. In the Pfaffian wedge power there can be at most twelve varied hopping two-forms and six pullback two-forms. The original oriented Pfaffian restricted to a great circle has degree at most $12\cdot2+6\cdot4=48$, independent of the final depth, field, volume and mass.

Its absolute value need not be a trigonometric polynomial. Interpolate the **signed** polynomial multiplied by $z^{48}$ at $n=97$ distinct points, and take absolute values of the interpolation identity. Each interpolation node may be chosen where the polynomial's absolute value is bounded by the mean of that same absolute value over the corresponding short interval. The estimates in [the three-leaf proof, (2)](three_leaf_inverse_moment.md) then apply to the absolute measure as well, using $n=97$ and the local log oscillation below.

Each of the six incident fine plaquettes costs at most $\beta$ in log derivative along a unit-speed quaternion great circle. A fine link belongs to at most eight first-level kernel supports, and the length of a path is at most nineteen. The log numerator and log Haar normalizer of each such kernel have derivatives at most $19t_1$ separately, the latter by averaging its derivative against its own real normalized kernel. All later factors are independent of that fine link given the intermediate links. At $j=1$ the surviving fixed final kernels are a subset of these same factors. Thus the absolute log derivative of the *gauge part* of the conditional density is at most $L=6\beta+304t_1$; no stiffness of a later layer enters. Normalized kernels for nonprescribed final edges integrate to one in the clamped law.

Apply the radial interpolation proof at $d=(1+L)^{-1}$. The real gauge log oscillates by at most one on each such cap. Its normalized conditional density with respect to full Haar is bounded by

$$
 D=2e\pi^3 n(2\pi n)^{n-1}(1+6\beta+304t_1)^3,\qquad n=97.      \tag{1}
$$

This bound holds given all other links and after conditioning on any subset of them by successive integration. For a set of $s$ original fine links the joint upper bound is $D^s$ against product Haar. It is independent of the clamped output values. At $m\ge0$ the trivial fine and intermediate histories show positive total mass also for clamped final gauge fields, since all final kernels are strictly positive. For $-1/2592\le m<0$, the noncommuting fine trial fields in [the all-depth entropy argument](entropy_all_depths.md) with its trial parameter $u=1/2$ give $\operatorname{Re}D_W(0)\ge9/512$ on a positive-Haar set, independently of the actual couplings in the law. This gives a nonzero absolute normalizer also in that interval for any final clamp. Zero conditional mass exteriors can be discarded.

## All-depth consequence of the original fine cube estimate

For an integer $L_0\ge2$ dividing the fine periods let $\lambda_B$ be the lowest free-boundary fine covariant Laplacian eigenvalue on each cube $B$ of side $L_0$. The [original exact Haar estimate, (12)–(14)](../../../stage35_followup_20261124/sources/conditional_density_and_full_sources.md) gives, with $q=L_0^3(3L_0-4)$ and $s=4(L_0-1)L_0^3$,

$$
 \mathbb P_{\rm abs}(\lambda_B\le u\mid\text{all outside fine links of }B)
 \le \min\{1,D^s(1024L_0^6 u)^q\}.
$$

This also holds conditional on fixed intermediate history wherever that conditioning has positive marginal probability. The Wilson real part dominates $m+\lambda_B$ on fields confined to the corresponding cube subspace after dropping positive crossing gradients in the global sum. The additional final lift $2Q_{(j)}^\dagger Q_{(j)}/(3^j-1)$ is nonnegative at each history. Hence counting singular values on the subspace with $m+\lambda_B>u$ and summing over cubes implies

$$
 \frac1{12V}\mathbb E_{\rm abs}\#\{s_i(A_j(m))\le u\}
 \le\min\{1,D^s[1024L_0^6(u-m)_+]^q\},\qquad u>0.              \tag{2}
$$

Here $(u-m)_+=\max\{u-m,0\}$. In the nonnegative-mass case integrating the unshifted upper bound yields for every $0<p<q$

$$
 \frac1{12V}\mathbb E\operatorname{Tr}|A_j(m)|^{-p}
 \le\frac{q}{q-p}(1024L_0^6)^p D^{sp/q}.                       \tag{3}
$$

This is uniform in depth, volume compatible with the cube, all clamped final gauge fields, $m\ge0$, and every later stiffness; the explicit cost contains the actual initial $\beta,t_1$. A $3^4$ cube already yields every $0<p<135$ on every compatible side-three history. For negative $m$, (2) is a small-singular fraction in absolute normalization. Integrating (2) then only bounds inverse moments of $|A_j(m)|+|m|$; it does not divide by a near-canceling signed partition or prove unshifted inverse moments. The separate [conditional intermediate-leaf estimate](all_depth_inverse_moment.md) removes the $\beta$ dependence at fixed stiffnesses and supplies a different weak-coupling consequence under an unclamped final gauge integral.
