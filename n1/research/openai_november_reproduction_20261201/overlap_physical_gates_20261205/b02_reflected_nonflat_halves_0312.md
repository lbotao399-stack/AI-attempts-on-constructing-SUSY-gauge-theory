# B02: exact Majorana RP on time-dependent reflected-copy gauge histories

Take the original four-dimensional adjoint Wilson overlap at \(M=1\), original even AP time torus, literal overlap operator and original hard plaquette collar. Inside the positive time half the gauge history may be spatially and temporally varying, nonflat and noncommuting. Take the **exact Wilson link reflection copy** on the negative half: spatial links copied without reversing the spatial path, temporal links copied with their oriented path reversed. At the two links crossing the reflection pair of cuts take identity adjoint transport (fundamental center is allowed). One cut is the original antiperiodic seam. No static assumption and no additional small-field condition inside either half are imposed beyond the original admitted collar and existence of the native Wilson sign. The entire Majorana graded half-polynomial Gram is positive as an *unnormalized native Gaussian with its actual oriented Pf*, separately for each such history. This is a reflected-copy statement, not a positivity claim for arbitrary independent gauge data on the two halves.

## Exact Wilson block signs

Use the unitary involution \(\Gamma=\gamma_4 R\), where \(R(t)=1-t\) aligns the two halves. Choose representatives \(t\in\{1-L,\ldots,L\}\) with \(N=2L\), plus \(t\ge1\), original AP sign on the wrap \(L\leftrightarrow1-L\). Denote the Wilson Dirac matrix at mass parameter 1 by \(X=D_W\). The Wilson reflection identity in a reflected-copy history is
\[
 X^\dagger=\Gamma X\Gamma .
\]
Indeed \(R\) reverses the temporal hopping path and reflects its actual oriented link (including the boundary AP sign), while conjugation by \(\gamma_4\) swaps the two spatial spin projectors; the onsite Wilson scalar is real. Thus \(K=\Gamma X\) is Hermitian. Its original site-space diagonal plus and minus blocks come exclusively from the two temporal hops across the reflection cuts. They obey
\[
 K_{++}=\gamma_4 X_{-+}\succeq0,\qquad
 K_{--}=\gamma_4 X_{+-}\preceq0
\]
after identifying the reflected time indices. At the ordinary cut \(0\to1\), the row on the negative side in \(X_{-+}\) has the forward hop \(-P_-\), \(P_\pm=(1\pm\gamma_4)/2\), so its \(\gamma_4\)-multiple is \(+P_-\). At the second cut the row on the negative side has the AP backward hop \(+P_+\), whose \(\gamma_4\)-multiple is also \(+P_+\). The corresponding two entries in \(K_{--}\) are \(-P_+\) and \(-P_-\). This explicitly retains the AP mark. The gauge copies and arbitrary nonflat slice dynamics within a half only affect offdiagonal blocks of K, so they do not enter these two signs.

For example, under the canonical fundamental chord \(<1/120\), the adjoint plaquette norm defect is \(<1/60\); the native Wilson gap assumed on this collar can also be taken from the standard \(M=1\) \(X^\dagger X\ge1-30\epsilon_{\mathrm{adj}}\) bound of [Hernández–Jansen–Lüscher](https://arxiv.org/abs/hep-lat/9808010), Eqs. (2.15)–(2.16). Its computation uses commutator estimates for the covariant translations, unaffected by multiplying the wrapping temporal shift by the AP sign. Thus the canonical Wilson sign in this geometry is well defined. The algebra below needs only its existence.

## Hermitian sign preserves the reflected diagonal inequalities

A general finite-dimensional lemma: if K is invertible Hermitian and \(J=J^\dagger=J^{-1}\) satisfies \(\{J,K\}\succeq0\), then \(\{J,\operatorname{sign}K\}\succeq0\). To verify it, write \(\Pi_p,\Pi_n\) for positive and negative **spectral** projections of K, not the geometrical halves. On the positive spectral subspace \(A=K|_{\Pi_p}>0\), the Lyapunov identity for \(J_{pp}=\Pi_p J\Pi_p\) and \(G_{pp}=\Pi_p\{J,K\}\Pi_p\) is
\[
 J_{pp}=\int_0^\infty e^{-tA}G_{pp}e^{-tA}\,dt\succeq0,
\]
obtained by differentiating \(e^{-tA}J_{pp}e^{-tA}\). On the negative spectral subspace the same argument with \(A=-K|_{\Pi_n}\) gives \(-J_{nn}\succeq0\). In the spectral splitting the anticommutator with \(\operatorname{sign}K\) has exactly these two diagonal blocks multiplied by 2, and offdiagonals cancel. This proves the lemma without positivity of \(J\) or any assumption about commutation of the geometric and spectral halves.

Apply it with \(J=I\) on the geometric positive half and \(-I\) on the negative half. The Wilson block signs are exactly \(\{J,K\}\succeq0\). Since \(K^2=X^\dagger X\), the full literal overlap satisfies
\[
 \Gamma D=\tfrac12\big(\Gamma+\operatorname{sign}K\big).
\]
The first summand is purely offdiagonal in the geometric halves. The lemma gives \((\Gamma D)_{++}\succeq0\) and \((\Gamma D)_{--}\preceq0\), in particular the genuine reflected crossing matrix \(\gamma_4 D_{-+}\) is positive semidefinite on the full half site–spin–color field space after reflection identification. This is a direct spectrum-free positivity certificate for the overlap polar factor in a time-dependent, nonflat reflected-copy gauge history.

## True oriented Majorana cone

Real adjoint gauge matrices give skew \(CD\). The exact native positive-exponent cross action therefore reads \(\sum_{s-,t+}\psi(s)^T C D(s,t)\psi(t)\), because its opposite block is the same Grassmann term after charge transpose and the one-half normalization. For the literal antiautomorphism \(\Theta\psi(t)=C\gamma_4\psi(1-t)\), the exact matrix \((C\gamma_4)^T=C\gamma_4\). Factor the full positive crossing matrix \((\Gamma D)_{++}\) into any rank-one Hermitian positive Gram decomposition. Inserting the charge factor in front of that decomposition gives precisely a sum of \(\Theta(L)L\) with L linear in the true plus-half Majorana generators. No periodic-time substitution, complex absolute weight, or inverse through a singular physical Majorana field is used. The same-half actions are reflected copies, since the polar formula gives \(D^\dagger=\Gamma D\Gamma\). The original Berezin reflection cone then proves the raw reflection inequality in all degrees; use the standard sign orientation as in [Kikukawa–Usui §§II,IV](https://arxiv.org/pdf/1005.3751). For literal positive mass \(D_m=mI+(1-m)D\) with \(0<m\le1\), the lattice contact stays in the same halves and the cross cone is scaled by \(1-m\). The orientation agrees at \(m=1\) with the positive on-site Pfaffian and extends to \(m=0\) by continuity. The raw form is positive even at possible massless zeros, and at any history with positive body it gives the normalized native inequality. Integrating any positive gauge weight supported on these reflected-copy histories preserves it, with the original Pf weighting.

This genuinely covers arbitrary *time dependence inside the independent positive half followed by exact reflection copy*, not merely static magnetic backgrounds. It cannot be transferred just by a conditional diagonal test to the ambient gauge integral, where the two halves usually have different spatial plaquette data. There \(K=\Gamma X\) need not be Hermitian; the Lyapunov lemma then cannot justify the cross pairing. Establishing a positive-definite kernel between **different** half actions or a controlled original-law comparison remains the actual ambient problem. No ambient B02 or score conclusion.


For completeness, the finite reflected Grassmann cone argument here has no implicit grading substitution. For homogeneous plus polynomials \(f,g\), order reversal of \(\Theta\) and moving \(f\) past \(\Theta(g)\) give cancelling parity signs in
\((\Theta f\,f)(\Theta g\,g)=\Theta(fg)fg\).
This applies to the even cross-action rank-one generators coming from odd linear L. For general plus polynomials extend by grading, or work with the even/odd test separately (odd/even cross expectation vanishes with even Grassmann action). The finite exponential of the even nilpotent cross action is consequently a positive sum of these cone products. The same-half even actions multiply the test by \(e^{A_+}\) and its reflected partner. Bare Berezin integration of \(\Theta(h)h\) only sees the squared modulus of the top plus-degree coefficient of h, with the standard positive orientation fixed once by the literal on-site mass-one check. Thus the result covers both even and odd native half tests, not only bilinear Gaussian Wick positivity.