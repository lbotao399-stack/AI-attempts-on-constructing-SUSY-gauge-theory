# B02: affine rank-four pressure for the literal reflected source's soft inverse error

Use the canonical AP overlap on its actual admitted gauge fields, in the normalization \(D+D^\dagger=2D^\dagger D\), and let \(p_0=|\operatorname{Pf}(CD)|=\det(D^\dagger D)^{1/4}\). All gauge averages below use the original positive Wilson/collar measure \(d\mu_g\), with the original \(Z=\int p_0\,d\mu_g\). This is an exact criterion for the same massless primitive source as the signed diffuse bridge, not a new action or a claim of B02 closure.

Put \(A=D^\dagger D\), \(K=(D-D^\dagger)/2\), \(\Pi=\mathbf1_{(0,1)}(A)\). The GW identities give \([A,\Gamma]=[A,K]=0\), \(\{K,\Gamma\}=0\), \(K^\dagger K=A(1-A)\), and \(D^{-1}=1-A^{-1}K\) off the nullspace. On \(\Pi\), \(W=K[A(1-A)]^{-1/2}\) unitarily exchanges the chiral subspaces and intertwines their \(A\)'s. The real-adjoint antiunitary \(\mathcal J\) has \(\mathcal J^2=-1\) and commutes with \(\Gamma,D,K\), and thus with \(A,\Pi,W\). One can restrict to \(p_0>0\) for the Gaussian two-field contraction; in these canonical sectors the mod-four zero-mode law gives at least four independent Grassmann zero slots on the complementary configurations, hence the primitive two-field saturated numerator vanishes there. No inverse on a zero fiber will be needed.

Let \(v=v(U)\) be the **right row of the actual primitive** of fixed chirality (the adjoint-valued marker and profile, not a standard basis comparison row); use the original reflected row \(u\) on the other side. The usual filtered chiral off-diagonal kernel replaces \(A^{-1}K\) by \((A+\epsilon^2)^{-1}K\). Write its difference as \(L_\epsilon=\epsilon^2 A^{-1}(A+\epsilon^2)^{-1}K\). The true right-source energy is
\[
 a_v=\|L_\epsilon v\|^2
 =\langle v,\tfrac{\epsilon^4(1-A)}{A(A+\epsilon^2)^2}\Pi v\rangle .
\]
Define the fieldwise detector \(w=\Pi\,\epsilon^2 (A+\epsilon^2)^{-1}(1-A)^{1/2}v\), and \(R_v=|w\rangle\langle w|+|\mathcal Jw\rangle\langle\mathcal Jw|\). Its true opposite-chirality companion is \(WR_vW^\dagger\); set \(B_v=R_v+WR_vW^\dagger\) (extend \(W\) by zero outside \(\Pi\)). This is rank at most four in complex dimension. Set
\[
 P_v(t)=\det(A+tB_v)^{1/4},\qquad t\ge 0,
\]
taking the nonnegative root. This is an auxiliary cofactor pressure in the original gauge measure, not the Pfaffian of a new local fermion action. It retains the original source field-dependence and actual AP history. If \(p_0=0\), the detector is precisely zero on the kernel and \(P_v(t)=0\) identically. If \(p_0>0\), the nonzero eigenvalues of \(A^{-1/2}B_vA^{-1/2}\) are \(a_v,a_v,a_v,a_v\) (or the detector is zero): antiunitary quaternionic partners at each chirality are orthogonal and equal-norm, and the \(W\)-partner is orthogonal by chirality and equal-norm by intertwining. Thus, exactly,
\[
 P_v(t)=p_0(1+t a_v),\qquad
 \mathcal P_v(t):=\frac{\int P_v(t)\,d\mu_g}{Z}
 =1+t\,\mathbb E_{\nu}a_v,\qquad d\nu=p_0\,d\mu_g/Z .
\]
No small-\(t\) expansion, finite mass insertion, source-independent trace replacement, or higher determinant susceptibility occurs. If \(\|v\|\le1\), \(0\le B_v\le1-A\) by the orthogonal quaternionic construction in the filtered frame, so for \(t\le1\) the auxiliary positive operator remains between 0 and 1. The formula works with a general bounded row by rescaling \(t\).

In the physical normalized primitive form the exact error obeys
\[
 \left|\mathbb E_\nu\langle u,L_\epsilon v\rangle\right|
 \le (\mathbb E_\nu\|u\|^2)^{1/2}
        \sqrt{\frac{\mathcal P_v(t)-1}{t}},
 \qquad t>0 .
\]
The same formula is applicable inside a gauge event when its pressure and covariance are both restricted to the event with the same normalizer. The absolute value of the signed error is controlled by this single rooted pressure increment. For the actual diffuse primitive result with bounded left norm, a vanishing rooted increment at **fixed** \(t>0\) suffices instead of \(|S_{\rm src}|\tau_\epsilon\to0\). If the source is rescaled by a factor \(z_N\), use the identity for the unscaled row and require \(z_N^2\sqrt{\mathcal P_v(t)-1}\to0\) when the left and right rows are scaled equally. Translation averages over an orthonormal basis of rows recover the older trace condition, but there is no factor of support volume for this marked row itself.

This is a potentially weaker, sign-safe source-specific target: in actual massless probability one must bound a **single rooted affine rank-four pressure**. Deterministic ordered-counting bounds alone do not suffice. In a GW-compatible spectral family take one nonexceptional quartet with \(A=\lambda I\) and choose \(v\) on it; then \(a_v\sim\lambda^{-1}\) for \(0<\lambda\ll\epsilon^2\), even though only four eigenvalues are soft. A fieldwise ratio bound fails precisely on these aligned quartets. The physical estimate must use the true weight and actual marker orientation; this algebra control is not a counterexample in the physical gauge ensemble. No rooted pressure bound, full reflected all-word form or score change is claimed here.

## Separating the cutoff-resolved band

The same identity holds with \(\Pi\) in the definition of \(w\) replaced by \(\mathbf 1_{(0,\eta^2)}(A)\). It then prices only the truly deep band \(0<\sigma(D)<\eta\); the complement is estimated separately in the original law. In particular, once cutoff-uniform counting controls the moderately soft band, the bound to prove is the rooted rank-four increment in the unresolved band, not an extensive mass susceptibility. No claim that the low-pass detector is a local term in a lattice action is needed.

The accompanying modular replay checks 27,972 determinant, norm, antiunitary-orthogonality and exact-zero calculations; the analytic proof uses the actual GW and adjoint symmetries, not modular search. Independent algebra audit accepted the determinant, singular-fiber, and source-rescaling steps.

## Exact signed rooted contrast, without taking the absolute value first

For a general \(\mathcal J\)-quaternionized detector vector \(z\) in the right chiral \(\Pi\) block, let \(\mathcal Q_z(t)\) use the same rank-four construction but \(z\) itself in place of \(w\). The affine coefficient is then \(\mathbb E_\nu\langle z,A^{-1}z\rangle\). Put \(a=A^{1/2}W^\dagger\Pi u\). The error kernel is \(L_\epsilon v=W A^{-1/2}w\), hence \(\langle u,L_\epsilon v\rangle=\langle a,A^{-1}w\rangle\). With the inner product conjugate-linear on the left, the exact **signed real** correction is
\[
 \operatorname{Re}\mathbb E_\nu\langle u,L_\epsilon v\rangle
 =\frac{\mathcal Q_{a+w}(t)-\mathcal Q_{a-w}(t)}{4t}.
\]
The analogous difference \(\mathcal Q_{a-iw}(t)-\mathcal Q_{a+iw}(t)\) gives \(4t\) times the imaginary part. Each pressure has unit intercept and is a nonnegative affine average in the same original law. The formula is equally valid with spectral restriction of \(w\) to the deep band; \(a\) can also be restricted to that band by the spectral orthogonality of \(A^{-1}\). This gives a second route: a one-sided comparison of **the two actual reflected-row pressures** can suffice even when the unsigned increment is too large. It is not an assertion that the two pressure increments individually vanish, or that their comparison has been established in the rough gauge law.

## Combining the moderate Weyl bound with both original source rows

There is more leverage than the crude criterion that the deep rooted pressure must vanish. Let \(\Pi_\eta=\mathbf 1_{(0,\eta^2)}(A)\). The deep error lands in \(\Pi_\eta\), so the left factor in Cauchy–Schwarz can be \(\Pi_\eta u\) rather than \(u\). If the physical left row is supported on the sites \(S_u\) and \(\|u(U)\|\le M_u\) fieldwise, positivity gives
\[
 \|\Pi_\eta u\|^2
 \le M_u^2\operatorname{Tr}(P_{S_u}\Pi_\eta P_{S_u}).
\]
Translation invariance of the original AP probability holds for the sitewise internal trace even when the AP seam is moved, since the move conjugates by site signs. It follows that \(\mathbb E_\nu \|\Pi_\eta u\|^2\le M_u^2|S_u|\,V^{-1}\mathbb E_\nu\operatorname{Tr}\Pi_\eta\). This did not assume independence of the gauge-dependent source row and the projector. With the [separate actual moderate Weyl estimate](OVERLAP_B02_ACTUAL_MASSLESS_MODERATE_WEYL_INVERSE_SOFT_WINDOW.md) \(V^{-1}\mathbb E_\nu\operatorname{Tr}\Pi_\eta\lesssim \eta^4\) at \(\eta=\beta^{-1/24}\), polarization and Cauchy give
\[
 \big|\mathbb E_\nu\langle u,\Pi_\eta L_\epsilon v\rangle\big|
 \lesssim M_u\sqrt{|S_u|\,\eta^4
              \frac{\mathcal P^{\rm deep}_v(t)-1}{t}}.
\]
This is the target with **both actual rows**: the rooted deep increment may grow, provided it is \(o((|S_u|\eta^4)^{-1})\). For fixed bounded row norms and \(T_s,L_s\le\beta^{1/500}\), the site support is \(O(\beta^{4/500})\), so any \(O(\beta^\kappa)\) deep rooted growth with \(\kappa<1/6-4/500\) suffices here. The independent moderate error is controlled at \(\epsilon=\beta^{-1/100}\) by \(O(\sqrt{|S_{\rm src}|}\epsilon)\). A simultaneous physical source rescaling multiplies the two-row bound by the product of the renormalization factors. No deep rooted growth estimate has yet been proved.

For the concrete finite contractible spatial Wilson-word marker, the left control is stronger. The traceless adjoint component is zero at the identity; deforming the finite contractible word to the identity by a bounded plaquette filling bounds its norm by \(C\sum_{p\in\mathcal T_x}d_p\), using true links in their parallel frames. (This additional estimate is for such markers, or another rule vanishing on a flat patch with the same local Lipschitz control.) The original massless law's per-plaquette second moment then gives
\[
 \mathbb E_\nu\|\Pi_\eta u\|^2
 \le \mathbb E_\nu\|u\|^2
 \lesssim \|\psi\|_2^2\,\frac{\log(2+\beta)}{\beta}.
\]
Using the minimum of this bound and the threshold-count bound above, the true unrescaled Wilson-word two-row error tends to zero if its exact right rooted pressure grows like \(O(\beta^\kappa)\) for any \(\kappa<1\), with fixed support-rule complexity and \(\|\psi\|_2=O(1)\). This is an improved sufficient criterion, not a bound on that pressure. It cannot be used for physically rescaled or more general rows without keeping the actual normalization factors.
