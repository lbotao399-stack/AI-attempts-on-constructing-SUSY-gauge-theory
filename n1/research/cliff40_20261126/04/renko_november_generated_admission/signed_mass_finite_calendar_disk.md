# A complex mass disk for the full finite-calendar Wilson–Majorana output

Issue #138, C15, PR #274. Input commit `d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a`. Human operator Renko6626. Hand proof by OpenAI Codex. Fix a compatible finite torus with the original thermal gluino seam, a nonempty finite calendar of gauge stages of ratios \(3^{j_i}\), \(j_i\ge1\), all original kernel parameters, and bare \(W=0\). Write \(N_f,N_c\) for fine and terminal site counts, \(d=6N_f,\ e=6N_c,\ L=3^{\sum j_i}\), \(B_c=4N_c\), \(t=\beta_{\rm last}p_{\rm last}\), with \(\beta_0\) the bare Wilson plaquette coupling. The theorem is uniform in the real terminal field \(V\) on this geometry. Its radius decreases exponentially with fine volume at fixed couplings and calendar. Physical real masses are intersected with the declared \(|m|\le1/2592\).

## Constants and conclusion

Put
\[
 k=1-1/\sqrt2,\quad r=k^2/8,\quad a=k^2/2,\quad b=(r-\tfrac12\sin(2r))/\pi,
\]
\[
 s=3^{-e}a^d b^{2N_f}\exp(-12\beta_0 N_f-2tB_c),\quad
 h=\big[(1-L^{-1})/2+(La)^{-1}\big]^{-1},\quad a_*=hs,
\]
\[
 F=14^d,\quad K=3F+(9/L)(2d)14^{d-1},\qquad
 \rho=\min\{1/2,\ s/(4F),\ a_*/[8(K+3F)]\}.
\]
Let \(J(V)>0\) be the integral of the bare gauge weight times **all** original tagged gauge kernels, with every integrated gauge field at its own stage and terminal \(V\) fixed. On \(|z|\le\rho\), the original unnormalized retained body \(\mathcal B(V,z)\) and generated quadratic obey
\[
 |\mathcal B(V,z)|\ge J(V)s/2,\qquad
 \operatorname{Re}D_{\rm out}(V,z)\succeq a_* I/(2F).
\]
The body is positive for real \(z\) in the disk. The normalized raw output, its retained quadratic and individual source coefficients with holomorphic bare mass dependence extend holomorphically across this disk. The result concerns the retained body with terminal fermions set to zero. The original physical partition also integrates the retained fermions and terminal gauge field.

## Physical polynomial and bounds

Divide the purely gauge weight by \(J(V)\) and denote expectation under that probability by \(E\). This mass-independent normalization cancels from all source ratios. At fixed full history apply the exact elementary Berezin convolutions, with \(A_i=Q_i/\sqrt3,\ q_i=A_iq_{i-1},\ c_i=I/3+A_i c_{i-1}A_i^T,\ (q_0,c_0)=(I,0)\). Write \(q,c\) for the last values. Thus \(\|q\|^2\le1/L,\ I/3\preceq c\preceq(1-L^{-1})I/2\). For \(M=D_W(0)+zI+q^Tc^{-1}q\), set
\[
 f=\sqrt{\det c}\,{\rm Pf}(C_fM)/{\rm Pf}(C_f),\qquad
 G=c^{-1}-c^{-1}qM^{-1}q^Tc^{-1}.
\]
Define \(Z=Ef,\ A=E(fG)\) by the polynomial extension of the products. Then \(\mathcal B=JZ\) and \(D_{\rm out}=A/Z\) since the unsourced retained polynomial has no linear term and its raw quadratic has the original factor \(-C_c/2\). In particular this ratio uses the actual oriented scalar even when a signed-mass history has a vanishing body.

For \(|z|\le1\), \(\|D_W(0)\|\le4+8\) by the eight unitary translations with spin projections. Since \(3/L\le1\), \(\|M\|\le14\). The charge \(C_f\) is unitary with \(|{\rm Pf}(C_f)|=1\). The squared magnitude of a skew Pfaffian equals the magnitude of its determinant, giving \(|f|\le F\). Before multiplication on the right by \(C_f\), each entry of \({\rm Pf}(C_fM)(C_fM)^{-1}\) is a signed principal Pfaffian with two rows and columns removed (zero on the diagonal), by Pfaffian expansion. Its magnitude is at most \(14^{d-1}\) by the singular-value determinant bound on that compression. Thus the operator norm of \({\rm Pf}(C_fM)M^{-1}\) is at most \(2d\,14^{d-1}\) wherever invertible. The same cofactor expression defines the product for all \(z\). The scalar and raw matrix polynomials have degree at most \(d\), including all singular fibers. It follows that \(|Z|\le F,\ \|A\|\le K\) on the unit disk. Cauchy's coefficient estimate, applied to unit-vector matrix elements and then summed for \(|z|\le1/2\), gives
\[
 |Z(z)-Z(0)|\le2F|z|,\qquad \|A(z)-A(0)\|\le2K|z|.
\]

## A positive-measure event for the original bare operator

On positive spatial links in directions 1 and 2 take homogeneous templates \(u_j=\exp(i\pi\sigma_j/4)\). Their adjoints \(R_j\) are quarter turns. At a spatial Fourier momentum the corresponding Hermitian Wilson terms are \(H_j=I-\operatorname{Re}(e^{ip_j}R_j)\). Spin and spectator coordinates are unchanged. Among phases \(0,\pm\pi/2\), select an eigenline \(P_j\) nearest to \(-p_j\) in circular distance. All other lines are at least \(\pi/4\) away, hence \(H_j\succeq k(I-P_j)\). Eigenvectors for \(R_1\) are \(e_1,(e_2\pm i e_3)/\sqrt2\), for \(R_2\) they are \(e_2,(e_3\pm i e_1)/\sqrt2\). The absolute inner product across the two bases is at most \(1/\sqrt2\). The largest eigenvalue of the sum of two rank-one projections is \(1+|\langle v_1,v_2\rangle|\), by its two-dimensional Gram matrix. Consequently \(H_1+H_2\succeq k^2 I\) at every momentum. The other two Hermitian terms are positive semidefinite for all links, including the signed temporal shift.

Let \(E_*\) require every one of the \(2N_f\) specified fundamental links to lie within angle \(r\) of its template. The adjoint norm perturbation on one link is at most \(2\sin r\le2r\); the norm change of each direction's full shift is at most the largest link difference by unitarity of the coordinate shift. Thus \(\operatorname{Re}D_W(0)\succeq aI\) on \(E_*\), for arbitrary remaining gauge links. Each link cap has normalized Haar mass \((2/\pi)\int_0^r\sin^2u\,du=b\).

The fine gauge action in the Boltzmann exponent is \(\beta_0\sum_p(1-\tfrac12{\rm tr}\,U_p)\in[0,12\beta_0N_f]\). Each final per-bond noise has price in \([0,2]\), so its maximum-to-minimum ratio is at most \(\exp(2t)\), with a common normalization independent of prediction and tag. After bounding these last factors, final label likelihoods sum to one and each previous full tagged transition integrates to one in its outgoing field and tags. Bounding the numerator below and \(J(V)\) above this way gives
\[
 E{\bf1}_{E_*}\ge b^{2N_f}\exp(-12\beta_0N_f-2tB_c).
\]
No restriction on histories enters the definition of \(Z\) or \(A\).

On \(E_*\), \(M(0)\) has least singular value at least \(a\). The original Pfaffian ratio is positive by charge reality and accretive homotopy to the identity, hence at least \(a^d\) by its squared determinant. Also \(\sqrt{\det c}\ge3^{-e}\). For \(x=M(0)^{-1}q^Tc^{-1}v\) the Schur energy is \(\|c^{-1/2}(v-qx)\|^2+\operatorname{Re}\langle x,D_W(0)x\rangle\). Cauchy–Schwarz applied to \(v=(v-qx)+qx\) therefore gives \(\operatorname{Re}G(0)\succeq hI\) on the same event. Everywhere else, \(f(0)\ge0,\ \operatorname{Re}(fG)(0)\succeq0\) by polynomial continuity from positive real mass, where accretivity and the exact Schur energy give both signs. The contraction estimate at positive mass and continuity give \(\|D_{\rm out}(0)\|\le3\). We have proved \(Z(0)\ge s,\ \operatorname{Re} A(0)\succeq a_* I\).

## Passage to complex mass and sources

On the stated disk \(|Z(z)-Z(0)|\le Z(0)/2\). The real scalar remains positive by reality. Write \(D_0=A(0)/Z(0)\). The exact identity
\[
 Z(z)(D_{\rm out}(z)-D_0)=(A(z)-A(0))-(Z(z)-Z(0))D_0
\]
implies \(Z(0)\|D_{\rm out}(z)-D_0\|\le4\rho(K+3F)\le a_*/2\). Since \(\operatorname{Re} D_0\succeq a_* I/Z(0)\) and \(Z(0)\le F\), this proves the claimed Hermitian floor also for complex \(z\).

All physical observables enter before the indicated Berezin integrations, with the original commuting and Grassmann variables, charge, relative signs, contacts, and saturation. Each fixed coefficient is the original raw finite integral divided by the same body wherever this normalization applies. The argument gives coefficientwise analyticity for polynomial or locally holomorphic bare source factors under compact domination, including the canonical hopping-source powers on this disk. Bounds for a prescribed simultaneous source norm, volume-uniform multistage admission and a critical or continuum trajectory remain open.

## Immutable inputs

- Original Wilson weight, canonical source and antiperiodic translation: `82be13a88f2fc0b8f30fa39f2201da0fc538b63f:n1/research/stage30_20261124/wilson/ward/current_and_ward.md`, lines 11–46. Charge, oriented Pfaffian, Gaussian convolution and Hermitian part: `f01793f6d1f7635210d5a1b0de8629b5596e675c:n1/research/october_route_20261125/w1_body_soul/README.md`, R.0, S.9, C.1–C.3, A.1.
- Original calendar and elementary normalized kernels: `cfdabc5d342474f46eaf425c24367afaa7c2d2e3:n1/research/october_recovery_20261125/ROUTE.md` §§0–1 and `dcca26f87e9dd50114da3be53f0aa06591ec14cc:n1/research/cliff40_20261126/01/composed_kernel_and_gap.md` (1), (4)–(8), (11)–(13).
- Tagged block kernel and per-bond noise: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464:YM/RG/Block.lean`, lines 36–79, 123–155. At the PR head above, this packet's `actual_massive_history_tube.md`, lines 18–55, 59–77, fixes the actual all-stage Schur, Pfaffian, gauge and source normalizations; `massless_all_finite_calendar_orbit_gap_extension.md`, lines 5–12, proves the contraction used here; `actual_dense_orbit_variation.md`, line 86, gives the Haar cap integral.
