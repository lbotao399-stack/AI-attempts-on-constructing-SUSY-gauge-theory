# C07: native noncommuting two-chord filter for the transverse dipole

Fix the true exterior-bond spanning tree used in the stabilizer selection rule; choose two distinct non-tree exterior chords. In its tree gauge keep all other exterior holonomies central (in particular they can be identities), and put the two genuine chord links in the quaternion orientations
\[
 A(t)=\sqrt{1-t^2}+ta,\qquad B(s)=\sqrt{1-s^2}+sb ,
\]
where \(a,b\) are orthogonal unit imaginary quaternions, and \(c=a\times b\). This is a chart of actual link histories, not a reweighting, duplicated history, or introduction of an auxiliary source. The version with identities gives a strict near-flat admitted chart for sufficiently small \(t,s\) and links near the staple; any collar boundaries are handled by the true density extended by zero. Only work where the actual staple is nonzero and use its actual covariant aligned coordinate \(q=u(E)(x+r\xi)\), \(r=\sqrt{1-x^2}\). Denote the **literal original** signed native Haar density in these coordinates by \(F(t,s,x,\xi)\); retain the actual radial Haar factor, Wilson factor, collar, Pfaffian, all source contacts and exact global denominator. The formulas also hold including any true positive scalar normalizer invariant under constant gauge conjugation.

Let \(D_j(t,s;x)=\int_{S^2}(\xi\cdot j)F(t,s,x,\xi)d\omega\) for \(j=a,b,c\), on the same radial shell \(x\). Rotations by \(\pi\) about \(a\) and about \(b\) keep the exterior tree and all other (central) chords fixed; they flip \(s\) and \(t\), respectively. The genuine staple re-centers covariantly, the radial Wilson weight and Haar factor are unchanged under either rotation, and the original contracted mark transforms as a scalar. Thus the exact parity table (in \(t,s\), respectively) is
\[
  D_a=(-,+),\qquad D_b=(+,-),\qquad D_c=(-,-).
\]
Spherical mean and absolute shell mass are \((+,+)\). AP phases are central and unaffected by these gauge rotations. The argument is at the level of raw signed densities, including at zeros. For \(t s\ne0\) the two holonomies are genuinely noncommuting, since \(AB-BA=2ts\,c\); only the fundamental center stabilizes both.

In particular the true transverse harmonic is **exactly** selected by the four-corner mixed difference
\[
 D_c(t,s;x)=\tfrac14\int_{S^2}(\xi\cdot c)
   [F(t,s,x,\xi)-F(-t,s,x,\xi)-F(t,-s,x,\xi)+F(-t,-s,x,\xi)]d\omega .
\]
Only actual gauge-related exteriors occur; this is a formula in the tensor components and not four independent physical gauge integrations. The same formula with radial integration also holds, with original radial weights inside F. There is no output from purely one-chord terms, even if either longitudinal dipole is large.

If the literal signed density on this chart is sufficiently differentiable and regularity is verified to justify moving those derivatives under the shell integral, put
\[
 K(x)=\int_{S^2}(\xi\cdot c)\,\partial_t\partial_s F(0,0,x,\xi)d\omega .
\]
Here \(\partial_t,\partial_s\) differentiate the complete original mark at the actual moving staple-aligned link, including the curvature/Pfaffian/source contacts and the density factors; it is not a derivative of a frozen source. For example \(D_c=ts\int_0^1\int_0^1\partial_t\partial_s D_c(\lambda t,\mu s;x)\,d\lambda d\mu\). The mixed derivative is even in each variable. If the absolute values of \(\partial_t^3\partial_sD_c,\partial_t\partial_s^3D_c\) are bounded by \(M_t,M_s\) on the rectangle, then
\[
 |D_c-tsK|\le |ts|(M_t t^2+M_s s^2)/6.
\]
This is Taylor's integral remainder along each coordinate (the first derivatives of the mixed derivative vanish on its respective axes). Thus a single verified exact coefficient \(K\ne0\) provides a stable conditional absolute angular anchor: when \(M_t t^2+M_s s^2\le3|K|\), \(\int |F|d\omega\ge|D_c|\ge |ts K|/2\). An integrated \(K\) and derivative bounds would analogously give the original conditional anchor without cancelling between radial shells. A nonzero witness would persist under sufficiently small true exterior perturbations wherever continuity and admission hold; no lower bound on the original ensemble probability of that neighborhood is asserted. No derivative or conclusion requires division by raw n or by the nodal mark.

The leading invariant is genuinely allowed by color alone. If \(X=u(E)^{-1}q=x+r\xi\), the exact **geometric tensor**, not a replacement for the signed physical source, is
\[
 \operatorname{Re}[X(AB-BA)]=-2rts(\xi\cdot c),\qquad
 \int \xi\,\operatorname{Re}[X(AB-BA)]\,d\omega=-\tfrac23rts\,c
\]
for probability Haar on the sphere. Consequently gauge covariance alone neither forces the mixed normal coefficient to vanish nor determines its sign. The gauge-invariant scalar \((\operatorname{Im}A\times\operatorname{Im}B)\cdot d=tsD_c\) has order \(t^2s^2\) under a nonzero \(K\); reporting \(d\) without the covariant frame would not define a physical orientation.

**Remaining physical gate.** This is a supplier/reduction, not a computation of \(K\) for the literal mark. It does not bound the signed-even shell mass or the actual top overlap penalty, does not produce cofinal flux, and does not establish a score. A possible next experiment is a fully contracted actual mixed derivative of the literal mark at central exterior with orthogonal chord tangent axes, with common physical source/clock and all staple-coordinate derivatives, followed by certified errors on the actual collar.
