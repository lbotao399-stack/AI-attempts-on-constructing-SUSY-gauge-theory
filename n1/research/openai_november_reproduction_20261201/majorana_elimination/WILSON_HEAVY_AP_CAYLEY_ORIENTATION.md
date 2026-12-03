# Heavy AP Pfaffian orientation under a physical seam deformation

Use the exact original Wilson state transfer at \(m=-1/2\) from the [dressed transfer calculation](WILSON_HEAVY_DRESSED_AP_STATE_TRANSFER.md). Keep the spatial history, fundamental links and AP source convention; only vary the temporal-gauge seam holonomy. Write \(M=\mathcal T_{N-1}\cdots\mathcal T_0\) for the full one-history monodromy and \(H\) for the sitewise adjoint rotation, acting in both state spin blocks. Assume the original oriented Pfaffian at the reference seam \(H=I\) is nonzero. The original recurrence with forcing is closed by \(\Phi_N=-H\Phi_0\), and \(\operatorname{Pf}\) means the original charge-normalized Pfaffian.

## Exact spectral crossing count on a Cayley ray

First suppose no site holonomy has adjoint eigenvalue \(-1\). Let
\[
 K=(I-H)(I+H)^{-1},\qquad H_s=(I-s K)(I+sK)^{-1},\quad 0\le s\le1,\qquad
 B=(M+I)^{-1}(M-I).
\]
The real skew matrices \(K\) are sitewise so(3), and every \(H_s\) is a physical sitewise adjoint rotation with a continuous fundamental lift starting at the identity. These are changes to actual temporal seam links, with the monodromy fixed. Exact factorization is
\[
 M+H_s=(M+I)(I+s BK)(I+H_s)/2.
\]
In particular the two external factors are nonsingular on the entire real segment, and zeros of the seam closure occur at \(s=-1/\lambda\) for real eigenvalues \(\lambda\le -1\) of \(BK\).

The **orders** of these zeros agree with the orders of the original Wilson determinant, not merely their nullities. To see this, relabel the original independent spinor coordinates to \(\Phi_t=(\psi^-_t,\psi^+_{t-1})\), \(0\le t<N\), imposing \(\psi^+_{-1}=-H_s^{-1}\psi^+_{N-1}\) in the relabeling; this is invertible real-analytic in \(s\). The original driven equations are carried to the equations \(g_t=\Phi_{t+1}-\mathcal T_t\Phi_t=B_t f_t\) by the invertible \(B_t=C_t^\dagger\gamma_0\), with the exact AP boundary in the last equation. Use the first \(N-1\) equations to eliminate \(\Phi_1,\dots,\Phi_{N-1}\) in order (each pivot is \(I\)); the remaining homogeneous coefficient is \(-H_s-M\) on \(\Phi_0\). Thus only nonvanishing analytic determinant factors multiply \(\det(M+H_s)\). The original \(\det D\) is the square of the real original oriented Pfaffian, so the algebraic multiplicity \(m_\lambda\) is even at every real \(\lambda<-1\) (and also at \(\lambda=-1\), continuing locally beyond the endpoint); a Pfaffian sign change occurs iff \(m_\lambda/2\) is odd. Consequently, if \(-1\notin\operatorname{spec}(BK)\),
\[
 \frac{\operatorname{sgn}p(H)}{\operatorname{sgn}p(I)}
 =(-1)^{\sum_{\lambda<-1,\ \lambda\ {\rm real}} m_\lambda/2}.
\]
If \(-1\) is an eigenvalue, the endpoint Pfaffian is zero. This needs no positivity of the slices and no palindrome, only a nonsingular identity-seam reference and its sign. For a spatial palindrome the reference sign is the known free-anchor sign. Central lifts of any seam link give the same original \(D\).

When the seam varies only on sites \(S\), the crossing polynomial reduces exactly by Sylvester to \(\det(I+s B_{SS}K_{SS})\) on those state sites, at most \(8|S|\) nontrivial eigenvalues (two adjoint color directions times four spin per site). Hence \(\|B_{SS}\|\max_{x\in S}\tan(\theta_x/2)<1\) suffices for no crossing. In a reflected history \(M\) is positive, so \(B=I-2(M+I)^{-1}\) is a Hermitian contraction. For its compressed product, \((B_{SS}K_{SS})^\dagger=-K_{SS}B_{SS}\), and the two product orders have the same characteristic polynomial. The spectrum thus pairs \(\lambda\leftrightarrow-\bar\lambda\) with algebraic multiplicities. There are at most \(4|S|\) negative real eigenvalues counted with multiplicity, hence at most \(2|S|\) Pfaffian sign-changing crossings on this one ray. The no-crossing criterion can allow angles beyond \(\pi/2\) whenever the compressed native AP response has sufficiently small norm. All of these are endpoint-spectral tests on the fixed original spatial history; they do not replace AP sources or alter the signed normalization.

For a generic matrix comparator the danger beyond the hemisphere is real: on a real plane \(M=\operatorname{diag}(r,r^{-1})\), \(r>1\), and \(H\) a plane rotation by \(\theta\), the determinant of \(M+H\) is \(2+(r+r^{-1})\cos\theta\), crossing zero strictly between \(\pi/2\) and \(\pi\). This is not a Wilson field example or a physical Pfaffian comparator.

## Reflected up to a local gauge rotation

For even \(N\), let \(L=\mathcal T_{N/2-1}\cdots\mathcal T_0\). Reflect the spatial links of the first half into the second half up to the same time-independent sitewise gauge rotation \(J\), so the second half product is \(J L^\dagger J^\dagger\). Put \(Q=J^\dagger H\). Then
\[
 J^\dagger(M+H)=L^\dagger J^\dagger L+Q.
\]
If \(\operatorname{Re}J^\dagger\succeq jI\) and \(\operatorname{Re}Q\succeq q I\) for \(j,q>0\), this matrix is accretive. In addition the exact state bridge from this seam closure to the central cut obeys \(\|L(M+H)^{-1}\|\le1/(2\sqrt{jq})\): if \(y\) solves the displayed accretive equation for forcing \(x\), then \(j\|Ly\|^2+q\|y\|^2\le\|x\|\|y\|\), and complete the square. This is a uniform estimate before the bounded physical endpoint factors, in the original state system. It does not assert a current-relative Ward bound at \(N/3\).

The original orientation is the free-anchor sign throughout this gauge-reflected cone. Interpolate independent first-half spatial links to identity while reflecting each history by the fixed lift of \(J\), then shrink the sitewise adjoint rotation angles of \(J,Q\) independently to zero and set \(H=JQ\) throughout; alternatively run the interpolation simultaneously. Their angles are strictly below \(\pi/2\), so the squared-norm accretivity test holds throughout; fundamental seam sign choices are invisible to the adjoint \(D\). For a plain palindrome \(J=I\), even or odd \(N\), one has \(M>0\), and \(\operatorname{Re} H\succeq0\) suffices for sign preservation by the same direct path, including rotations exactly at \(\pi/2\).

There is a quantitative nearby chart: if the actual second half differs by \(E\) from \(J L^\dagger J^\dagger\), put \(S_0=I+L^\dagger L\). Original oriented sign is preserved on any physical path from the gauge-reflected reference through histories with the same positive \(j,q\) and
\[
 \|S_0^{-1/2}J^\dagger E L S_0^{-1/2}\|<\min(j,q)
\]
at every point, with \(L\) evaluated on that path. This follows by the accretive floor of the normalized reference, and is only a path guard, not a sign inference from the endpoint alone. No physical measure dominance of any of these charts, unrestricted integrated heavy Ward sign, or new score is proved.

The same crossing test works relative to any nonsingular seam anchor \(H_0\) of known orientation on the fixed spatial history: replace \(M\) by \(H_0^\dagger M\) and \(H\) by \(H_0^\dagger H\), and lift the physical relative ray starting at \(H_0\). The low-rank reduction persists, although the Hermitian-contraction pairing requires a positive relative monodromy. This covers changes whose absolute holonomy has eigenvalue \(-1\) provided the chosen relative seam rotation has none, or permits a sequence of such rays with individually nonsingular intermediate anchors. Algebraic replay: 1,526 exact modular matrix cases checked the factorization, low-rank determinant reduction and reflected \(\lambda\leftrightarrow-\bar\lambda\) polynomial symmetry.
