# Finite-range covariant single-insertion Wick subtraction in a static Wilson gap

Keep the native static Wilson–Majorana Gaussian transfer, spatial links arbitrary in space, trivial temporal seam and ordinary AP thermal circle. Set \(a=N^{-1}\). The claim is a replacement for the **onsite linear Wick mixing** in the mixed-color contact prescription, not a contact extension on the fluctuating ensemble. Fix a dimensionless Nambu gap \(d>0\), independent of \(N\), as detailed below. All kernels used in the replacement are polynomials in original spatial covariant shifts, transform under the actual onsite gauge frame, and have spatial range \(O_d((\log N)^2)\) lattice units, hence range tending to zero in physical units.

## Native functional calculus and a gapped domain

In the pinned native notation let \(T_i\) be the covariant unitary spatial translations, and put
\[
 b=4+m-\tfrac12\sum_i(T_i+T_i^\dagger),\quad
 P=i\sum_i(\epsilon\sigma_i)(T_i-T_i^\dagger)/2,\quad
 S=L^\dagger\,\operatorname{diag}(b,(b^{-1})^T)\,L,\qquad
 L=\begin{pmatrix}I&0\\P&I\end{pmatrix}.
\]
For \(|m|\le1/2\), \(I/2\preceq b\preceq8I\), \(\|P\|\le3\), and \(I/128\preceq S\preceq128I\). Let \(B=S-I\) and assume \(\operatorname{dist}(0,\operatorname{spec}B)\ge d\). The vacuum creation projector is \(\Pi=(I+\operatorname{sgn} B)/2\), or the complementary projector in the opposite creation convention, because \(\log S\) has the same sign decomposition. Below fix the native convention once; changing it uses the same error estimate.

This domain includes actual noncommuting, spatially inhomogeneous near-identity heavy backgrounds at \(m=-1/2\) from AP_NATIVE_NONFLAT_STATIC_COLLISION. In the flat heavy field the free dimensionless energy satisfies
\[
 \cosh E-1=\frac{(-1/2+w)^2+\sum_i\sin^2 k_i}{2(1/2+w)},\qquad w=\sum_i(1-\cos k_i)\in[0,6].
\]
Outside \(w\in[1/4,3/4]\) the squared mass numerator is at least \(1/16\). Inside it, \(\sum_i\sin^2 k_i=\sum_i d_i(2-d_i)\ge(5/4)w\ge5/16\), where \(d_i=1-\cos k_i\). Hence \(\cosh E-1\ge1/208\). If either eigenvalue \(s=e^{\pm E}\) satisfied \(|s-1|\le1/32\), then \((s-1)^2/(2s)\le1/1984\), a contradiction. For \(\sup_{x,i}\|\operatorname{Ad}U_i(x)-I\|\le K/N\) in a common trivialization, the previous native matrix bound or direct telescoping gives \(\|S-S_{\rm flat}\|\le384K/N\) at the same mass. This supplies \(d=1/64\) for large \(N\), uniformly in spatial inhomogeneity. The approximation below does not require knowing a gauge trivialization once the invariant spectral gap is verified.

## Finite-range covariant polynomial projector

Use
\[
 G_n(b)=\tfrac18\sum_{j=0}^{n-1}(I-b/8)^j,\qquad
 \widetilde S=L^\dagger\operatorname{diag}(b,G_n(b)^T)L,\qquad \widetilde B=\widetilde S-I .
\]
The inverses are not evaluated: \(G_n\) has range at most \(n-1\), and \(\|G_n-b^{-1}\|\le2(15/16)^n\), so \(\|\widetilde B-B\|\le32(15/16)^n\). Choose \(n\) with this at most \(d/2\). Then \(B,\widetilde B\) have a common gap \(d/2\) and \(\|\widetilde B\|\le130=:H\). The self-adjoint resolvent formula for sign and the resolvent identity give
\[
 \left\|\tfrac12(\operatorname{sgn}\widetilde B-\operatorname{sgn} B)\right\|
 \le \frac{\|\widetilde B-B\|}{2(d/2)} .
\]
Indeed the difference integrates a product of resolvents bounded by \(((d/2)^2+t^2)^{-1}\) with prefactor \(1/(2\pi)\).

Write \(c_j=\binom{2j}{j}4^{-j}\), \(X=I-\widetilde B^2/H^2\), \(q=1-(d/2H)^2\). The actual approximation is
\[
 \widetilde\Pi_{n,k}
 =\tfrac12\left[I+\frac{\widetilde B}{H}\sum_{j=0}^{k}c_j X^j\right].
\]
By scalar binomial expansion on the spectrum, \(0\preceq X\preceq qI\), \(c_j\le1\), and the projector error is at most
\[
  \frac{32(15/16)^n}{d}+\frac{q^{k+1}}{2(1-q)}.
\]
For any fixed power \(M\), choose \(n,k=O_{d,M}(\log N)\) to make this \(\le N^{-M}\). The range is at most \((2k+1)(n+2)\). This proof avoids imposing boundary conditions on a locally compressed operator, which could introduce edge modes and invalidate the gap. The constants may be large (especially for the binomial tail); this is a constructive locality estimate, not the most efficient numerical evaluator.

All transformations are gauge equivariant. A site gauge transformation conjugates the covariant shifts by the bundle gauge representation and acts on the Nambu double as that representation plus its complex conjugate. The block transpose above then transforms in the conjugate factor. Polynomial evaluation therefore conjugates \(\widetilde\Pi_{n,k}\) in exactly the same way as \(\Pi\). No eigenbasis or Wilson path ordering beyond the original local shifts is needed.

## Transfer back to the actual onsite blade

Let \(r_c\) denote the one-particle coefficients of the real canonical onsite color rows \(p_c\), \(\|r_c\|=\sqrt2\). Use the original vacuum-contraction convention with \(\Pi\), and make the approximate covariance by replacing \(\Pi\) by \(\widetilde\Pi_{n,k}\). Antisymmetrize the resulting onsite \(3\times3\) array before using its off-diagonal entries. The exact off-diagonal covariance is already antisymmetric by CAR. This makes the prescription transform tensorially on the real three-color frame and keeps the reality of the Hermitian blade; it does not assume the polynomial itself is an exact quasifree polarization or use it to replace any state. If desired use explicitly \((C_{cd}-C_{dc})/2\) and leave the diagonal CAR constants unchanged.

With \(X_c=N^{3/2}p_c\), the native Wick subtraction from \(iX_1X_2X_3\) is \(i(C_{12,N}X_3-C_{13,N}X_2+C_{23,N}X_1)\). Replacing its covariance by the local polynomial prescription changes this operator by at most \(6N^{9/2-M}\) in norm, by \(\|X_c\|=N^{3/2}\) and \(|\Delta C_{cd,N}|\le2N^{3-M}\). Equivariance also follows by viewing the linear counterterm as the contraction of the antisymmetric color two-form with the invariant color volume form.

To quantify that this matters for the original balanced insertion, lift the two exact half-shifted fields by the static Gaussian transfer. Conjugation by half a lattice clock acts on a linear CAR factor by \(S^{\pm1/2}\) in the native creation convention; its norm is bounded uniformly by the pinned bounds on \(S\). Thus the unbalanced Wick cubics, exact and local, transported by these short shifts have norm \(O(N^{9/2})\), and the shift of their difference has norm \(O(N^{9/2-M})\). The **original** balanced difference divided by \(a\) then has norm \(O(N^{11/2})\), with replacement error \(O(N^{11/2-M})\); a fixed Hermitian phase does not matter. For two ordered such insertions inside the half, replacing the pair changes its unrenormalized buffered AP Hilbert–Schmidt half-transfer by \(O(N^{11-M})\), uniformly over any bounded Riemann-summed test. Indeed telescope the two insertions, keep all intervening positive heat factors intact, and bound the heat adjacent to an endpoint with physical buffer \(\eta>0\) in Hilbert–Schmidt norm, the others in operator norm. The dimensionless gap bounds every nonzero creation energy below by \(c_d N\) in physical units, while the number of modes is \(O(N^3)\); hence \(\operatorname{Tr}e^{-2\eta H_N}\) is uniformly bounded after setting the ground energy zero. The actual AP partition stays at least 1 in the same normalization. No approximate spectral projector appears in this heat or AP vacuum.

Taking \(M>11\) makes this single-insertion scheme change vanish even for the normalized unsmeared-at-a-spatial-point ordered balanced pair, before any separate time-diagonal subtraction. This is not a construction of those pair counterterms as finite-range gauge functionals. It requires a dimensionless gap, not merely a positive physical gap of order \(N^0\). As \(d\) shrinks like \(1/N\), the binomial degree in this proof can exceed the box size and no locality statement follows. No extension to the tuned trajectory or new score follows.

The companion passed **29,576 exact rational checks** of geometric inverse tails, sign-series tail enclosures over rational spectral fixtures, finite stencil range, gauge conjugation, color-volume contraction, and the explicit heavy-gap arithmetic. The general static functional calculus and buffer bounds above are analytic.
