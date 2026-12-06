# C15: full mixed ternary capture, defect density and an averaged terminal crossing

Consider the real ternary block dictionary that keeps the covariantly transported block averages of all adjoint colors and both Weyl sectors. This is a full mixed dictionary, not the arbitrarily sparse retained dictionary from the original C15 target. Let \(P\) be its projection, \(D=(I+V)/2\), \(X=V|X|\) the original Wilson kernel polar factor, \(M\ge\||X|\|\), and \(W=I+\Re X\) the ordinary Wilson positive spatial-temporal Laplacian half-form. The actual admitted gap gives \(|X|\succeq1/\sqrt2\). On a unit vector,
\[
\langle W\rangle\le1-1/\sqrt2+2M\|Dv\|.
\]
This follows by writing \(V^\dagger=-I+(V^\dagger+I)\), whose second term on \(v\) has norm \(2\|Dv\|\) by overlap normality.

On a good ternary cell all plaquettes in the coordinate-path fillings have adjoint defect at most \(.01\). In the usual coordinate tree gauge one internal link differs from identity by at most six times that defect; use a sufficiently smaller threshold for any other fixed finite path convention. The open Cartesian block \(P_3^4\) has graph Laplacian gap 1 on the complement of constants. Apply its cellwise Poincaré bound and compare the covariant edge gradients to ordinary ones, obtaining
\[
\|(1-P)v\|^2\le(\sqrt{2\langle W\rangle}+.12)^2+\|Q_{\rm bad}v\|^2,
\]
where \(Q_{\rm bad}\) projects onto all sites in the bad cells. On \(\|Dv\|\le.025/M\) the squared bracket is less than \(.95^2\); on the other vectors use the kinetic energy. Thus
\[
D^\dagger D+\tau P\succeq gI-\tau Q_{\rm bad},\quad
g=\min\{(.025/M)^2,.0975\tau\}.
\]
It gives a true uniform terminal gap on the strict good subcap, even with nontrivial holonomy, and a rank bound for eigenvalues of \(B=\gamma_5(D+\tau P)\) in \([-g/2,g/2]\): their space has dimension at most \(2\tau\,\operatorname{rank}Q_{\rm bad}/g\) by the preceding energy bound and division by \(g/2\). In contrast a one-Weyl dictionary at a flat charged AP resonance misses the opposite-chirality zero space, so the full terminal gap cannot be claimed for it.

On the original positive scalar-tilted law for this full mixed \(P\), the factor \(|\operatorname{Pf} C(D+\tau P)|\) is bounded above by \(e^{CV}\) and on the near-identity link event bounded below by \(e^{-CV}\) by the just proved uniform gap. That event has Haar cost at most \(CV\log\beta\), bounded collar cost \(CV\), and Wilson \(\beta S=O(V)\) using radius \(c\beta^{-1/2}\). The exact \(\beta/2\) normalization comparison gives \(\mathbb E S/V\le C\log\beta/\beta\) in this tilt, so \(\mathbb E\,\operatorname{rank}Q_{\rm bad}/V\le C\log\beta/\beta\) from the strict bad-cell threshold and fixed cell counting. No flat-globally aligned event is assumed typical.

Use \(S_t=\operatorname{Re}(B-it)^{-1}\) for \(0<t\le t_0\). Both \(\|P S_t P\|\) and \(\|P B^+ P\|\) are at most \(1/\tau\) by the exact compressed-resolvent argument, with literal fixed-terminal limit through zeros. For the remainder \(P(B^+-S_t)P\), the high piece \(|B|>g/2\) has operator norm \(O(t^2)\); subtract it to bound the low piece uniformly in operator norm and by rank \(O(\operatorname{rank}Q_{\rm bad})\). Therefore the expected squared Hilbert–Schmidt difference divided by \(V\) is \(O(t^4+\log\beta/\beta)\). Weighted resolvent locality of \(S_t\) bounds its per-entry tail by \(C t^{-1}e^{-ct d}\). Summing entry squares in dimension four, the expected volume-normalized squared terminal crossing beyond distance \(L\) is at most
\[
C\{\log\beta/\beta+t^4+t^{-6}e^{-ct L}\}.
\]
This vanishes along a suitable \(t\asymp\log L/L,\ \beta,L\to\infty\). It is an actual averaged crossed-terminal estimate for full mixed averages on their own positive scalar tilt. It does not prove a local uniform crossing for sparse dictionaries, fluctuating gauge-mixture covariance, signed Ward marks, or the complete C15 gate.
