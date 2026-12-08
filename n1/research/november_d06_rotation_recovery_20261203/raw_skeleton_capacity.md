# Thin capacity of the actual raw coarse skeleton fiber

D06 Issue #300 / PR #303, Wilson–Majorana regulator, human Renko6626. Input PR #303 `b70747d5a6fa9e1e015883f16f6c69e0578161d0` and its [source-weighted raw coarse skeleton result](coarse_skeleton_scalar_projection.md). Native Dot Astra astra_measure and root derivation; separate proof_audit mathematical review, fresh_scope_audit November donor/source review, astra_exact finite algebra checks. No Codex. This is a uniform stiffness **obstruction for this raw dictionary**, not a proof of lack of correlation decay or of failure of D06.

## 1. Exact conditional coordinates and actual signed regulator

Keep the same joint calendar
\[
a=(36\,3^n)^{-1},\quad P=3^n,\quad N=36\,3^{2n},\quad
\beta=4\log N/K,\quad \ell=3^{\lfloor\theta n\rfloor},\qquad 0<\theta<1,\ K>0.
\]
Use any original strictly negative mass `-b_2/beta <= m <= -b_1/beta` for fixed `0<b_1<b_2<b_pole` (in particular the selected common mass from mass_selected_variance.md). The gauge action is the original Wilson E=sum_p(1-Re tr_f(U_p)/2); the gluino precision is the original adjoint Wilson D, with spatial P and temporal AP, not a lifted or normal overlap precision. The original signed normalization on this calendar is from PR53 `548321c0d44bf166c895ad11d69bf25978425a54`, `wilson/signed_window/critical_mass_subpole_signed_chessboard.md` blob `f2f17d338387bba7ef075c905fcffe116fae9151`, Eq (1)–(5). We never condition on the no-mark event, and never assert that identity links belong to it.

For the raw retained dictionary of the input, every positive coarse edge is the ordered product of the ell fine links of the same coordinate direction, starting at a coarse vertex. These paths are disjoint as fine-link sets (vertices can be shared). For each path choose one solved link; replace its coordinate by the coarse product and keep the other fine links. Left/right multiplication invariance of Haar proves the exact product Haar disintegration in these coordinates, for all coarse products. In particular varying a link outside all straight paths never varies any solved link. We analyze the **actual locally positive numerator** `exp(-beta E) Pf(CD)` around the all-identity gauge field, as an unnormalized density relative to this conditional product Haar, with all coarse products equal to I. This is a Hessian of the potential `S=beta E-log Pf(CD)` in the natural Lie tangent norm and not a Lebesgue-chart density with the Haar Jacobian included, a Ricci-curvature estimate, or the positive-lift potential on a marked box. No division by an unknown signed conditional denominator is used.

## 2. The unlifted flat precision is gapped and has positive orientation

At the identity field, the Fourier symbol is `D(p)=(m+W)I+i sum_j gamma_j sin p_j`, with `u_j=1-cos p_j`, `W=sum_j u_j`. Anticommuting Hermitian Wilson gamma matrices give the exact singular energy
\[
(m+W)^2+\sum_j\sin^2 p_j
=m^2+2(1+m)W+2\sum_{i<j}u_i u_j\ge m^2.
\tag{1}
\]
Here \(m>-1\) eventually, so the unlifted flat gap is at least \(b_1/\beta\). The AP coordinate at even N has \(p_4=(2k+1)\pi/N\), never a multiple of \(\pi\). Thus no real mass on the continuation path from m through zero to positive mass zeros this symbol. The original real Majorana orientation is positive by continuation from the positive accretive Wilson mass, as in PR53. In particular for each finite cutoff there is an open identity neighborhood with strictly positive original Pfaffian, and the actual local log density is smooth. Equation (1), not the uniform native lift, supplies the gap at this point.

The real Hessian of \(\log p\), \(p=\operatorname{Pf}(CD)\), at identity in product exponential coordinates is
\[
K_{ef}=\tfrac12\Re\operatorname{Tr}
(G D_{ef}-G D_e G D_f),\qquad G=D^{-1},
\tag{2}
\]
for any fixed unit Lie algebra generators at the two indicated links. This is the ordinary finite derivative of \(\log|\det D|/2\); no singular inversion anywhere in this neighborhood. Each one-link derivative has support on its two endpoints (at most 24 spin-color rows) and O(1) norm, the second mixed derivative is zero for distinct links, and the same-link second derivative has the same support/norm bound. These statements hold with the AP signs, which have unit magnitude.

Let d be the periodic fine graph distance between stored initial sites. The gap and finite hopping range give
\[
\|G_{xy}\|\le C\beta\exp(-c d(x,y)/\beta).
\tag{3}
\]
For completeness, conjugate D by the diagonal weight \(\exp(s d(\cdot,y))\). This changes D in operator norm by at most C|s| for |s| small: finitely many neighboring blocks per row and column, each bounded, and the distance is 1-Lipschitz. Choose \(s=c/\beta\) so the inverse of the conjugated D exists by Neumann perturbation with norm at most \(2\|G\|\). Its (x,y) block yields (3). Equations (2)–(3) and finite rank then give a row envelope for the full potential Hessian \(H=\mathrm{Hess}_{I}(\beta E-\log p)\):
\[
|H_{x\mu b,y\nu c}|\le C\beta^2 e^{-c d(x,y)/\beta}
\tag{4}
\]
(uniform finite-volume constants, Wilson plaquette Hessian local O(beta), endpoint offsets absorbed). All Lie tangents are in a fixed Euclidean orthonormal color basis.

## 3. Full gauge invariance eliminates a constant Hessian mass term

Each first derivative at I is zero: global gauge conjugation fixes I and acts by the adjoint rotation on that link's tangent; there is no nonzero invariant linear functional. Local periodic gauge invariance then gives the exact null space of all pure gauge gradients at I:
\[
H\nabla\eta=0
\tag{5}
\]
for any periodic site Lie-algebra-valued eta. Indeed differentiate the identity \(dS_U[V_\eta(U)]=0\); the derivative of the vector field term is killed by stationarity. This also checks that the Hessian restricted to tangents here is not a coordinate-dependent nonstationary artifact.

Fix one link direction mu and color b. Let h_xy denote the same-direction same-color block of H. Its row sum obeys
\[
|r_x|=|\sum_y h_{xy}|\le C\operatorname{poly}(N,\beta)e^{-cN/\beta}=:\varepsilon_N .
\tag{6}
\]
To see this, use a periodic cutoff affine site gauge parameter centered at x: on a coordinate chart with radius N/8 use the affine coordinate in direction mu, times the selected color generator and the appropriate sign for the gradient convention. Smoothly cut to zero within radius N/4 (e.g. Lipschitz function of max norm scaled by N). All differences are uniformly bounded, and its gradient equals the unit constant mu-direction vector in an inner ball. Equation (5) says H applied to that gradient is zero. The difference from the unit constant field, including other link directions, is supported a distance at least N/8-O(1) from x. Summing (4) on this tail proves (6). This is why the finite torus winding response is paid without assuming a constant link tangent itself is a periodic exact gradient.

By real Hessian symmetry the identity holds without any reliance on spin-seam translation or Fourier midpoint conventions:
\[
H[A,A]=\sum_x r_x A_x^2-\tfrac12\sum_{x,y}h_{xy}(A_x-A_y)^2
\tag{7}
\]
when A has only the selected direction and color. For every periodic displacement h, use an elementary shortest coordinate path and Cauchy–Schwarz. After summing over x, translation of the summation indices gives \(\sum_x|A_{x+h}-A_x|^2\le |h|_1^2\sum_{x,i}|A_{x+e_i}-A_x|^2\). Apply (4) and \(\sum_h\beta^2 e^{-c|h|_1/\beta}|h|_1^2\le C\beta^8\) in four dimensions, by counting shells. Hence
\[
|H[A,A]|\le\varepsilon_N\|A\|^2+C\beta^8\|\nabla A\|^2.
\tag{8}
\]
The bound explicitly includes the original Pfaffian curvature, rather than substituting pure-gauge quadratic action. Epsilon_N is superpolynomial in a and N on the stated logarithmic calendar.

## 4. A large subspace missed by the raw paths

Let the transverse three-site coordinates be x_perp, and \(B=\{x_\perp:\ x_i=0\pmod\ell\text{ for all }i\ne\mu\}\). The removed links in direction mu are exactly those with x_perp in B (for all x_mu). Choose
\[
L=\left\lfloor N/(10\ell^{3/2})\right\rfloor,
\]
and take all real transverse trigonometric polynomials f on the N^3 torus, frequencies \(|k_i|\le L\), zero constant coefficient. For late cutoffs L grows, and \(2L<N/\ell\). For every translate B+z, character orthogonality on the coarse grid of side N/ell eliminates all nonzero frequency differences \(k-k'\) with these bounds. Thus
\[
\sum_{B+z}|f|^2=\ell^{-3}\sum_{x_\perp}|f|^2,\qquad
\sum_{B+z} f=0.
\tag{9}
\]
There is no smooth interpolation or continuum approximation in these sampling identities. In particular, for any late cutoff 2L<N/ell and L>=1, the zero mean is exact on every shifted grid.

Extend f independently of x_mu and set \(A_\mu(x)=(1-1_B(x_\perp))f(x_\perp)T_b\), all other components zero. The curve \(U_{x,\mu}(t)=\exp(tA_\mu(x))\) leaves every fine link on every raw straight path equal to I, so fixes every coarse product **exactly**, not only to first order. Its tangent lies entirely on free nonskeleton links in the conditional chart. It is divergence-free since independent of x_mu, hence orthogonal to periodic pure gauge gradients; by (9) its mean is exactly zero, so not a harmonic constant/toron. Its norm is
\[
\|A\|^2=(1-\ell^{-3})N\|f\|_{2,\mathrm{trans}}^2 .
\tag{10}
\]
Use \(w=1-1_B\) and \(\Delta_i(wf)=w(x+e_i)\Delta_i f+(\Delta_i w) f(x)\). The first term has squared norm at most \(C(L/N)^2\|f\|_2^2\) by exact discrete Fourier orthogonality and \(|e^{2\pi ik_i/N}-1|\le2\pi |k_i|/N\). The second is supported on \(B\cup(B-e_i)\), has multiplier bounded by 1, and by (9) squared norm at most \(2\ell^{-3}\|f\|_2^2\). The mu term vanishes. Thus
\[
\|\nabla A\|^2\le C[(L/N)^2+\ell^{-3}]N\|f\|_{2,\mathrm{trans}}^2
\le C\ell^{-3}\|A\|^2.
\tag{11}
\]
Equations (8)–(11) prove a uniform quadratic bound on an injective **real** subspace of physical transverse tangents of dimension \((2L+1)^3-1\), of order \(N^3\ell^{-9/2}\):
\[
\sup_{A\ne0\text{ in this subspace}}
\frac{|H[A,A]|}{\|A\|^2}
\le C\beta^8\ell^{-3}+\varepsilon_N
=o(\beta/\ell^2).
\tag{12}
\]
The ratio of the leading bound to beta/ell² is \(C\beta^7/\ell\to0\). The modulus here is a bound on quadratic forms restricted to the subspace, not a spectral absolute-value count. By the finite-dimensional min-max principle the restricted Hessian on the gauge-transverse constrained tangent has at least this many eigenvalues **at most** the displayed threshold; if it is indefinite those eigenvalues may be negative. Only this one-sided statement is asserted.

The free-link chart's potential Hessian is continuous for finite cutoff on the local positive-Pf neighborhood; the strict failure of a given beta/ell² bound persists for this fixed free-link subspace in an open neighborhood of coarse products and free links. This is a local chart statement, not an estimate of the probability of that neighborhood, nor an assertion that this same subspace stays exactly gauge-transverse at every nonflat background.

## 5. Implication and limits

The input proved that the whole raw dictionary misses the complete scalar covariance, which remains inside the conditional fibers. The present calculation shows that the natural hoped-for *uniform beta/ell² fast-shell potential Hessian* cannot be obtained from holding those raw line holonomies fixed: the codimension-three paths have too little capacity even at the positive flat original field, modulo gauge gradients and constant modes. This also excludes such a lower bound weakened by any fixed inverse polylogarithmic factor. The unresolved soft subspace is large, not merely one winding mode. The bound suggests that a thin-path fiber would need a different analysis or a longer effective scale; it does not prove a sharp lower stiffness or optimal mixing time.

This is not a uniform Hessian claim in another metric, a bound on the actual Haar conditional Poincare/log-Sobolev inequality (the full geometric curvature is different), nor a failure of typical-field conditional mixing. No lower bound on the original physical scalar covariance or its angular defect follows. In particular there is no contradiction with the native gauge predictor, which retains substantially different variables, or with full D06. It does not apply directly to the owner's m=0 history (flat gap at least b1/beta used throughout). No new G entry, score, or other-task change.

The next missing input remains actual same-history source-weighted **interior** angular covariance control, or a renormalized retained dictionary that gives genuine quantitative decay rather than merely raw mean decoupling. The proof here specifically eliminates the naive fast-shell strong-convexity approach on the raw dictionary at its advertised cell scale; it is not a new plan to spend further rounds on raw holonomy variants.

## 6. November source audit

Live donor PR #268 was inspected at `2aa531747d7ad396684661f4f2f855f4192aa845`, compared with `b8939839c904e980df7748c9db890a0669d8752d`. Its two new files are overlap-only: `n1/research/openai_november_reproduction_20261201/overlap_physical_gates_20261205/rg_native_compact_index_prevalence_1342.md` blob `9642b4b6cf25f8fe7ca3776720d0ac3eb40e728c`, and `n1/research/openai_november_reproduction_20261201/overlap_physical_gates_20261205/ward_native_toron_hard_pressure_hessian_1312.md` blob `68ab743d3c70cf99cf3afb0c8db962e8b4274f52`. Compact topological insertion under the compensated overlap law and a hard overlap toron log-Pf comparison for normal matrices do not supply the original Wilson even scalar covariance.

The pinned repository `yang-mills-group/OpenAI-QCD-20261104` at `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` was separately audited through its immutable source declarations: `proof/YM/Siro/Step.lean` (blob `30a4d7149b614b76806078aaf0ec5437398a20d8`, angQ L12–13, Brawl L14–23, acrossQ L28–53, jet_line L64–70), `proof/YM/Siro/Obel.lean` (blob `00fbb851b5e0d94903c4471e588838cb7bf56a3e`, spurs L26–34, purred L41–49, channel L50–53, stood L73–77, opened L106–114), `proof/YM/Gust/Tundra.lean` (blob `4ee662bff747ad6cea13cb7a1e80d296f572463d`, quake L59–64), `proof/YM/Gust/Malt.lean` (blob `8b0b5164a53fe0c20ad02caa59e5b808e5f5362b`, windWard L38–47), and `proof/YM/Siro/Cape.lean` (blob `1ca1408b2482072f62fb680054fe817617209304`, SimpleK L23–39). Source read, not donor Lean replay. Its collinear angular Ward identity is needed for all derivative-descendant labels, with pointwise regularity and exterior stress flux; not only scalar reflection parity on axes. For two scalar points, writing \(L_{ij}=x_i\partial_j-x_j\partial_i\), parity alone gives \(L_{ij}C(re_i)=0\), but its derivative descendant needs \(\partial_j L_{ij}C(re_i)=r\partial_j^2C(re_i)-\partial_i C(re_i)=0\). The exact centered finite difference on the axis for the corresponding lattice first-order angular operator is
\[
D_j^a L_{ij}^a C(te_i)
=at(D_j^a)^2C(te_i)-\tfrac12[D_i^aC(te_i+e_j)+D_i^aC(te_i-e_j)].
\]
Here \((D_j^a)^2=D_j^a\circ D_j^a\), not the nearest-neighbor second difference. The existing common-M Fourier bound and scalar RP do not establish this physically normalized collinear derivative relation or the calibrated pointwise hierarchy. The support-only balanced EOM contacts are zero off coincidence and do not supply the ordinary surplus nontrivial fields. Thus no shortcut from axial symmetry to the donor's propagation step.
