# Overlap C07: exact quartic and a rooted bound on the true product-chart law

Input: actual plus-exponent first factor-three precision block, C01–C04 at the reviewed overlap assessment, exact hard coarse gauge map of uv20_exact_blocking.md, original compact \(SU(2)\) smooth collar and one Majorana. This is a **partial** result. The actual conditional quartic formula is global on every nonempty fiber. The quantitative connected locality below is for the normalized actual law *restricted to a specified convex small chart* at flat coarse output, including arbitrary flat holonomies. It is not a replacement for the unrestricted normalized fiber.

## 1. Exact unconditional fourth coefficient at fixed coarse gauge field

Let \(G=(D_m+Q^TQ)^{-1}\), \(A(U)=3C_c(1-QGQ^T)\), and \(F_m(U)=\operatorname{Pf}(C_f(D_m+Q^TQ))\). The latter is strictly positive on the complete admitted support by accepted C03, including where the original unlifted physical Pfaffian vanishes. Retain the exact positive law
\[
 d\mu_{\bar U}(U)=
 \frac{\prod_p W_\beta(U_p)\, F_m(U)}
 {\int_{\operatorname{fiber}(\bar U)}\prod_p W_\beta\,F_m\,dH_{\mathrm{free}}}\,dH_{\mathrm{free}}(U)
\tag{1}
\]
on each fiber of positive denominator. Haar disintegration uses the exact ordered product of three original links on each coarse link. There is no soft gauge kernel, missing denominator, conditioning out of a physical kernel stratum, or additional physical unlifted Pfaffian in this law. It is the law of the scalar **before** integrating \(\chi\). The physical retained Grassmann density, and its resulting retained Pfaffian if integrated, remain distinct. The fine scalar \(3^{-6V_c}\) cancels only when taking the ratio to the \(\chi=0\) same-fiber scalar.

The full exact normalized generating density at zero fine odd source is \(\mathbb E_{\mu_{\bar U}}\exp(\chi^TA(U)\chi/2)\). For any four full retained spin/color/position rows \(v_i\), set \(a_{ij}=v_i^T A(U)v_j\). The normalized *raw* degree-four alternating coefficient is
\[
 \mathbb E[a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}].
\tag{2}
\]
Factor the full mean quadratic Gaussian, i.e. take the finite exterior logarithm and subtract its exact degree-two part. The log-interaction degree-four coefficient is
\[
 \operatorname{Cov}(a_{12},a_{34})
 -\operatorname{Cov}(a_{13},a_{24})
 +\operatorname{Cov}(a_{14},a_{23}).
\tag{3}
\]
Covariance here is complex bilinear, not sesquilinear. If the action is defined as minus the log, use the overall negative of (3). Equations (2)–(3) hold for every component and all coincidences, and keep all three Wick pairings; factorizable products of mean quadratic entries in (2) are not rooted interactions. They follow from the Pfaffian of the four-row compression and the degree-four log term \(-(\rho_2)^2/2\); no physical or coarse inverse enters. All other C04 tag coefficients stay in the original polynomial, although this gate concerns zero fine tag.

## 2. Actual hard-product forest and a global deterministic reduction

In each \(3^4\) root cell choose the increasing-coordinate tree, with a vertex's parent obtained by deleting its last move in the largest nonzero coordinate. Gauge-transform these 80 internal tree links per cell to identity, fixing every coarse root gauge. This is an exact Haar triangular change of variables: in the original 320 free links/cell, the tree links instead become independent Haar orbit gauges, and the remaining 240 root-fixed nonforest free links remain independent reference Haar. The two initial links of each prescribed root-to-root coarse product are tree links; the last link is then fixed to \(\bar U_{X,\mu}\) in forest gauge. The fine plaquette weight and \(F_m\) are invariant, and \(A(U)\) on coarse root indices is unchanged by this root-fixed gauge transform. Orbit Haar cancels from (1).

Define the reference fine field \(U^0\) by identity links internal to each cell and \(\bar U_{X,\mu}\) on every edge crossing between cells \(X,X+\hat\mu\). At flat \(\bar U\), \(U^0\) is exactly flat, including arbitrary coarse holonomy and wraps. For any admitted \(\bar U\), the following deterministic inequality holds edgewise in forest gauge:
\[
 \|U_e(U_e^0)^{-1}-1\|\le\sum_{p\in\mathcal P(e)}\|U_p-1\|,
 \qquad |\mathcal P(e)|\le18.
\tag{4}
\]
Internal edge: append its hop in direction \(\mu\) to the tree path to its initial endpoint and commute it left across only higher-coordinate moves, at most 6 swaps, to obtain the terminal tree path. Crossing edge: the initial residual coordinate \(x_\mu=2\). Commute the appended \(\mu\) hop left across the higher-coordinate suffix (at most \(\sum_{\nu>\mu}x_\nu\) swaps); then move the entire resulting \(3\mu\) run left across the lower-coordinate prefix (at most \(3\sum_{\nu<\mu}x_\nu\) swaps). The total is at most 18. The comparison path is now exactly the prescribed coarse straight path then the terminal tree path. Each swap inserts a conjugated elementary plaquette, with either orientation; telescope unitary products. All plaquettes used lie in the one/two involved cells (choose the corresponding covering lift at a wrap). Repeated plaquettes can be counted as repeated occurrences. In particular the entire admitted forest fiber lies in the unique relative principal chart \(\|U_e(U_e^0)^{-1}-1\|\le18/120<1\); this does **not** say that its relative chart domain is convex or contains every hybrid of allowed fields.

At a flat reference, differentiate the same path identities in any Lie-algebra tangent \(u_e\) with forest and prescribed coarse edges fixed. Every transported curl term is the full covariant plaquette differential \((d_{U^0}u)_p\), and its transport is orthogonal. Hence \(|u_e|\le\sum_{p\in\mathcal P(e)}|(d_{U^0}u)_p|\). Sum squares and use that each nearby plaquette can occur only a fixed number \(M\) of times across all these local fills. It follows that \(\|d_{U^0}u\|_2^2\ge c_0\|u\|_2^2\) with \(c_0=1/(18M)>0\), uniform in volume and flat holonomies. This gives a genuine hard-product transverse gauge Hessian gap without a soft gauge kernel.

## 3. Rooted bound for an explicitly normalized true-law chart

At flat \(\bar U\), write \(U_e=e^{u_e}U_e^0\) on the free links. Take fixed coordinate cube \(\mathcal P_r=\prod_{e,a}[-r,r]\) for \(r>0\) sufficiently small, keeping every plaquette in a strictly positive neighborhood of \(w\) near identity. The actual chart conditional law is exactly \(\mu_{\bar U}(\,\cdot\,\vert\mathcal P_r)\), not a Gaussian comparator; its scalar potential in these coordinates is
\[
 V_\beta(u)=\frac\beta4 S_W(U)-\sum_p\log w(U_p)-\log F_m(U)-\sum_e\log J_{\rm Haar}(u_e)
\tag{5}
\]
up to a constant, with the genuine local Haar Jacobian. The small chart is inside the admitted fiber and has strictly positive denominator at fixed volume. On this cube, the \(\log w\) and \(\log J_{\rm Haar}\) Hessians are bounded and finite range. C03 weighted rooted series implies a cutoff-uniform exponential row/column Hessian bound for \(\log F_m\) there: anchor one derivative in the rooted norm, bound the second via its label's path distance and count that derivative in the analytic radius; changes to exponential coordinates use only uniformly bounded one-link coefficient derivatives.

At \(u=0\), the Hessian of \(S_W=2\sum(2-\operatorname{Tr}U_p)\) is the covariant plaquette quadratic form up to the fixed positive generator normalization, and hence is strictly positive by (4). All plaquette Hessians are finite support with uniformly bounded third derivatives near the flat references. The global matrix difference of Wilson Hessians has operator norm \(O(r)\) by absolute row/column sums, not \(O(Vr)\). Shrink \(r\) so that at least half the flat Hessian margin remains. Then for all sufficiently large \(\beta\), (5) obeys simultaneously
\[
 \nabla^2 V_\beta\succeq k\beta I,\qquad
 \sup_i\sum_j e^{s_0 d(i,j)}|(\nabla^2 V_\beta)_{ij}|
 +\sup_j\sum_i e^{s_0d(i,j)}|(\nabla^2 V_\beta)_{ij}|\le C\beta ,
\tag{6}
\]
with fixed \(s_0,k>0\) and constants uniform in admitted compact \(m\in[0,1]\), volume and flat holonomies on that chart. Since the collar is contained strictly inside positive support here, unbounded derivatives at its true boundary are not being assumed bounded.

For clarity, (6) gives a direct weighted covariance estimate on this product cube. With the reflecting heat semigroup \(P_t\) of \(L=\Delta-\nabla V_\beta\cdot\nabla\), let \(w=\nabla P_t f\) and \(W_{ii}=e^{s d(i,i_0)}\). Differentiation gives \(\partial_t w=Lw-(\nabla^2V_\beta)w\). The component normal to a coordinate face has Dirichlet value zero, and tangential components have Neumann derivative zero there (differentiate the original Neumann condition tangentially). Thus the scalar diffusion contribution is nonpositive in the weighted energy by integration by parts. This calculation can first be made for compatible smooth test data; the weak reflecting heat equation and weighted \(H^1\) approximation give the bound for bounded smooth chart coefficients on the compact rectangle. Edges of faces add no surface term. The conjugated Hessian differs from the ordinary Hessian by \(O(s\beta)\) in operator norm using \(|e^{s(d(i,i_0)-d(j,i_0))}-1|\le s\,d(i,j)e^{s d(i,j)}\) and (6). For small fixed \(s>0\),
\[
 \|W\nabla P_t f\|_{L^2(\mu|\mathcal P_r)}
 \le e^{-k\beta t/2}\|W\nabla f\|_{L^2(\mu|\mathcal P_r)}.
\]
Using stationary integration of the semigroup and convex connected chart, the centered \(P_t f\) tends to zero; the same inequality at \(W=1\), together with a fixed-volume cube Poincaré estimate, suffices to justify the integrated identity. Integrate \(\frac{d}{dt}\mathbb E[(P_t f)h]=-\mathbb E[\nabla P_t f\cdot\nabla h]\); for complex functions use the modulus and vector Cauchy–Schwarz to conclude
\[
 |\operatorname{Cov}_{\mu|\mathcal P_r}(f,h)|
 \le \frac{2}{k\beta}\|W\nabla f\|_2\|W^{-1}\nabla h\|_2.
\tag{7}
\]
The covariance is genuinely under the restricted original law (5).

For every full spin/color matrix entry \(A_{xy}\), C04 anchored kernels imply
\[
 \sup_{\mathcal P_r}|\partial_i A_{xy}|
 \le B e^{-b(d(x,y)+d(x,i))}.
\]
Indeed every network connects the two coarse roots and the marked fine link, so its length dominates each of those distances and at least half their sum. One-link coordinate derivatives preserve the bound. In (7) choose \(i_0=x\) and use \(e^{-sd(i,x)}\le e^{-sd(x,z)}e^{sd(i,z)}\). Polynomial growth of fine graph balls then gives
\[
 |\operatorname{Cov}_{\mu|\mathcal P_r}(A_{xy},A_{zw})|
 \le \frac{C'}\beta e^{-b'(d(x,y)+d(z,w)+d(x,z))}
\tag{8}
\]
for some \(b'>0\) independent of volume. Apply (8) separately to all three response pairs in (3). Since each exponent bounds the length of a spanning tree connecting all four sites and its kernels are absolutely summable, the quartic is bounded in the rooted norm
\[
 \sup_{x}\sum_{y,z,w} e^{\sigma \tau(x,y,z,w)}
 \|\mathcal V_4(x,y,z,w)\|_{\rm full\ spin,color}
 \le C''/\beta
\]
for small \(\sigma>0\), where \(\tau\) is the minimal fine-graph tree length. For each pairing sum independently along its three tree distances and absorb the fixed finite spin/color dimension to pass from entries to the displayed block norm. This is not only a bound on a trace or selected Wick contraction.

## 4. What is missing on the full hard constrained fiber

The exact (2)–(3) are global, but (8) has only been proved on \(\mathcal P_r\). If a free relative link fails a threshold \(r_0\), (4) forces one plaquette in its local fill to have defect \(>r_0/18\). For a prescribed set of \(k\) free links, greedily select a subfamily of at least \(k/M'\) with disjoint fill neighborhoods, using a fixed counting constant \(M'\). A normalized full-law simultaneous plaquette estimate \(\mu_{\bar U}(\text{all specified }k'\text{ plaquettes bad})\le \varepsilon^{k'}\) would then give simultaneous relative-link tail \((18\varepsilon)^{k/M'}\) by this local selection and union bound. Such a **full conditional** estimate has not been established here. A deterministic collar bound, an unrestricted gauge partition estimate, or a partition normalized solely inside the chart cannot substitute. Even a small total chart-complement probability by itself only bounds a mixture covariance error uniformly, not with spatial summability. The full nonconvex fiber still needs an actual normalized defect/replica coupling or equivalent spatial covariance control including all complement configurations and hard-support hybrids, as well as any desired curved coarse extension. No C07 score claim.

### Explicit failure of product-geodesic convexity (independent parent diagnostic)

Choose residual vertex \(x=(0,0,1,0)\) in one cell and vary only the two off-forest internal links \(U_1(x)=q,\ U_2(x+\hat1)=r\); neither is on a retained-axis root path. All coarse links remain identity. Put \(q=r=e^{\theta e_3/2}\) in quaternion notation. Their unique common elementary plaquette has angle \(\theta\); every other affected plaquette has angle at most \(\theta/2\). If \(r_0\) is the positive radial support angle of the underlying bump \(f\), the convolution \(w\) is positive for \(\theta<2r_0\) and zero for \(\theta\ge2r_0\) by the triangle bound and a midpoint positive overlap. Here \(r_0\ge1/240\) since \(2\sin(r_0/2)=1/240\).

Consider product geodesics \(q(t)=q e^{t e_1}\), \(r(t)=e^{t(-e_1-\epsilon e_2)}r\) with \(\epsilon=1/1000\). The target plaquette angle satisfies \(\theta'(0)=0\) and
\[
\theta''(0)=\epsilon^2\cot\theta-2\epsilon<-0.001
\qquad (r_0\le \theta<2r_0).
\]
Indeed cyclically multiply \(qr=e^{\theta e_3}\) in the scalar part; the second derivative of the two intervening exponentials is \(-\epsilon^2-2\epsilon e_3\). At \(\theta\uparrow2r_0\) the derivative of \(-\log w(\theta)\) diverges on a sequence (already by the endpoint blowup and mean value theorem). Thus its Hessian along this product geodesic is unbounded negative there, while all other plaquette-collar, fixed finite \(\beta\) Wilson, and C03 fine Pfaffian derivatives stay bounded. Taking a midpoint just outside the cap and both sufficiently small signed geodesic displacements inside also gives direct failure of geodesic convexity of this actual hard fiber. This check does not rule out some different global coordinate method, but it forbids extending the chart Hessian proof by simply invoking radial collar convexity.
