# An actual fixed-exterior neutral anchor at the bare AP toron resonance

This supplies the previously hypothetical conditional analytic anchor on genuine resonant commuting flat exteriors and small open neighborhoods of them. It does not assert that these exteriors are typical in the incoming vacuum. Keep the original temporal antiperiodic seam, original admitted fundamental links, original adjoint half-overlap, and actual unchanged positive-half chiral terminal source \(P\) of fixed rank. Set \(V=N^4\). The cut patch has fixed lattice radius \(R\) chosen first, and \(J=e^{-\kappa d(\cdot,S_R)}\) is the original estimating contact from the preceding Gram comparison.

## 1. A single actual link shifts every resonant charged zero mode

Take spatial links identity and constant Cartan links only across the treated cut, with fundamental angle giving adjoint phase \(-1\) on the two charged colors. Place the actual spin seam there by its usual site-sign rephasing. In charged colors its spin sign is canceled; the charged shifts are literally periodic, spatial and temporal, in a fixed flat frame. The neutral color retains the actual AP clock. The only zero modes of \(D_*\) are the zero-momentum charged modes: four spin components for each of the two colors, a complex eight-dimensional space \(K\). Write \(\Pi\) for its projection. The real neutral/chart Pfaffian vanishes at the central field due to these accidental modes, not to a nonzero index.

Change one actual temporal link in the cut patch by \(U_l(z)=U_l(0)\exp(zi\sigma_3/2)\), for a small real \(z\) independent of \(N\). On the charge label \(q=\pm1\), compressing the infinitesimal changed forward shift between normalized charged constant modes gives \(iq/V\), and the backward derivative gives its opposite. These factors are literal: the unit-amplitude single changed Hop goes between constant normalized fields \(V^{-1/2}\), and the original AP sign on that hop is multiplied by the central adjoint \(-1\). The scalar Wilson laplacian's compression therefore cancels, while the compressed derivative of the ungraded Wilson matrix is \(\gamma_4 iq/V\). On \(K\), the Wilson Hermitian matrix \(H_*\) is \(-\Gamma\). The compressed change of \(H\) is \(\Gamma\gamma_4 iq/V\), which maps between its eigenvalues \(+1,-1\). The divided difference of the actual sign on that pair is exactly one, and so the literal half-overlap derivative on \(K\) is
\[
 \Pi \dot D\,\Pi\big|_q = \frac{iq\gamma_4}{2V}
\]
up to the common orientation of the forward coordinate. Its minimum singular value is \(1/(2V)\) on the entire \(K\). The result is for an actual local gauge variation, not an independent fermion boundary twist or an added mass.

## 2. The local Schur correction is \(O(z^2/V)\), not a volume-amplified error

Let \(G_*=D_*^+\) be the inverse on \(K^\perp\), zero on \(K\). From the free charged periodic-zero-removed and neutral AP Fourier formulas, \(\|G_*\|\le C N\), and each site/internal column has Hilbert norm at most \(C\): square the inverse multiplier and use \(V^{-1}\sum_{p\ne0}|p|^{-2}\le C\) on the allowed four-dimensional grids. Therefore for the fixed exponential mask \(J\),
\[
 \|G_*J\|_{\rm HS}+\|JG_*\|_{\rm HS}\le C_R,\qquad
 \|J\Pi\|\le C_R V^{-1/2}.
\]
In the same complex local link disk, the common gapped Wilson contour gives
\(\Delta(z)=D(z)-D_*=J K(z)J\) with \(\|K(z)\|_1\le C_R|z|\) and \(\|K(z)-zK'(0)\|_1\le C_R|z|^2\). To see the trace norm, after the two localized contour resolvents the kernel is bounded by an exponential separately from either endpoint; the sum of norms of all site matrix units is finite uniformly. The quadratic remainder follows from Cauchy in a fixed smaller disk for this trace-class-valued holomorphic function.

On \(K^\perp\) write \(C_z=\Pi^\perp D(z)\Pi^\perp\). Its relative perturbation from \(D_*|_{K^\perp}\) has trace norm \(O_R(|z|)\), by \(\|G_*J\|\) and the localized \(K(z)\). For small fixed \(z\), the complement inverse exists and its determinant ratio is bounded above and below by positive constants; the latter follows by expanding \(\operatorname{Tr}\log(1+\mathcal K)\) for the trace-class relative perturbation of norm less than \(1/2\). The same inverse identity gives \(\|C_z^{-1}\|\le C_R N\), and, when extended by zero, \(\|C_z^{-1}J\|+\|JC_z^{-1}\|\le C_R\). The exact Schur block on \(K\) is
\[
 \Pi D(z)\Pi-\Pi\Delta(z)\Pi^\perp C_z^{-1}\Pi^\perp\Delta(z)\Pi
  =z\Pi\dot D\Pi+O_R(z^2/V).
\]
This uses a factor \(V^{-1/2}\) at each endpoint and the bounded localized complementary resolvent, not the global \(N\) norm. For \(0<|z|\le z_R\) its singular values are comparable to \(|z|/V\), and all fields remain admitted. Thus the true positive massless anchor on this same exterior satisfies
\[
 \operatorname{Pf}(CD(z))
 \asymp_R |\det{}'D_*|^{1/2} \,|z|^4 V^{-4}.
\]
The same block inverse gives \(\|D(z)^{-1}\|\le C_{R,z}V\) at a fixed nonzero \(z\).

## 3. The actual root contact has the same reduced scale, and the quartic price is polynomial

For \(c=1\) or \(2\), add the actual estimating contact \(W=cJ^2\) to \(D_*\). Its compression on \(K\) is
\(\Pi W\Pi=(c V^{-1}\sum_x J(x)^2)1_K\asymp_R V^{-1}1_K\).
The positive Schur complement \(F_W\) of \(W\) on \(K^\perp\) obeys \(0\le F_W\le c\Pi^\perp J^2\Pi^\perp\) and factors through \(\Pi^\perp J\) with a bounded PSD middle factor. Its relative complementary determinant lies between one and a fixed constant: apply the determinant lemma with the positive factor of \(F_W\), use accretivity of \(G_*\) there for the lower bound, and the uniformly bounded local trace norm for the upper. The exact block determinant hence gives
\[
 p_{cJ,*}:=\operatorname{Pf}(C[D_*+cJ^2])
          \asymp_R |\det{}'D_*|^{1/2}V^{-4}.
\]
Moreover \(\|(D_*+cJ^2)^{-1}\|\le C_R V\). For clarity the Woodbury formula on \(D_*|_{K^\perp}+F_W\) preserves the \(O_R(N)\) full and \(O_R(1)\) \(J\)-marked inverse bounds, because the positive-contact middle inverse is an accretive contraction. The remaining block-inverse terms each use \(\|(\Pi W\Pi)^{-1}\|=O_R(V)\), \(\|\Pi J\|=O_R(V^{-1/2})\), and the same marked complement; the retained kernel correction is \(O_R(V)\) and the cross blocks \(O_R(\sqrt V)\).

Apply the previous true complex-chart estimate centered at \(D_*\): its normalization \(M=p_{J,*}\) is strictly positive, and the fixed sufficiently small nonzero \(z=z_0\) within the real subchart gives a uniform anchor ratio \(p(D(z_0))/M\ge c_R>0\). Cauchy's derivative bound may now be centered at \(z_0\), still inside the smaller complex polydisk, giving a fixed-volume actual Haar denominator on this exterior. The reference rooted quartic coefficient satisfies
\[
 G_{2J}(0)/M
   =\frac{p_{2J,*}}{M}e_2(\{\mu_i(P[D_*+2J^2]^{-1}P)\})
   \le C_R V^2
\]
for arbitrary original fixed-rank chiral \(P\) staying inside the half. This keeps even macroscopic actual terminal rows; it does not assume their zero-mode overlap small. The previous exact conditional Haar upper then gives the rooted quartic-to-bare chart ratio \(O_R(e^{2\delta_R\beta}V^2)\), where \(\delta_R\) is the touched Wilson energy oscillation on the fixed local chart. The outgoing one-cut winding's conditional **original** four-row weight relative to this incoming bare chart is thus
\[
 O_R\big(\xi_b^2 e^{-(a_R-2\delta_R)\beta}V^2\big)
 =O_R\big(N^{6-4a_R+8\delta_R}\big).
\]
The reference wound insertion on the locally pure-gauge toron has the same local Wilson cost as on the identity background: after the buffer tree frame the constant cut transport disappears, and the fundamental mixed plaquettes give the same wound spatial differences. The fixed template can have \(a_R>3/2+2\delta_R\), since its fixed-radius reference cost grows as \(c_gR\), and \(\delta_R\) can be made small after choosing \(R\). This yields a vanishing true conditional exceptional-source weight on the prescribed toron chart.

The estimates also extend to a positive-measure (at each cutoff) exterior sup-link neighborhood of this reference of radius \(c_R V^{-2}\). Indeed the actual gap-Lipschitz bound gives \(\|\delta D\|\le C\|\delta U\|_\infty\); at the reference \(p_{J,*},p_{2J,*}\) and the fixed nonzero bare anchor their inverse norms are \(O_R(V)\). Relative determinant log variations are then \(O_R(V^2\|\delta U\|_\infty)\) by dimension \(12V\), and the inverse norm bounds persist by a Neumann series. The rooted coefficient still uses its actual \(P\); its bound only needs rank and norm. Collar margins and conditional gauge estimates persist. Nothing here bounds the incoming probability of these exterior neighborhoods on the actual thermal family, and no typical anchored quartic estimate, score, or B02 closure follows.