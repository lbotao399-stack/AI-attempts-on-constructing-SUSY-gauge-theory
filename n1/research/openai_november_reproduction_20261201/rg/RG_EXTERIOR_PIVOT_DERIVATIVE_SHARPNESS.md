# A link-independent Pfaffian pivot and its local derivative scale

Use the complete augmented skew matrix, including every source/contact row needed for the mark. Decompose by a fixed active space of dimension \(a\) containing the endpoints of the updated link and all appended marks, and its exterior. The exterior block \(P\) is independent of the link. For a threshold \(\tau\ge0\), a skew unitary congruence on the exterior alone splits \(P=P_{\rm high}\oplus P_{\rm low}\), counting singular values once per skew pair. Put the whole kernel and all pairs of singular value \(\le\tau\) in the active part. Then the elimination pivot \(P_{\rm high}\) is invertible and independent of the updated link, with \(\|P_{\rm high}^{-1}\|<1/\tau\) for \(\tau>0\). The exact identity on this chart is
\[
p(U)=\operatorname{Pf}(P_{\rm high})\operatorname{Pf}\big(S(U)+Q(U)^T P_{\rm high}^{-1}Q(U)\big)
\]
up to the fixed congruence determinant. The dimension of the second Pfaffian is \(a+\dim P_{\rm low}\). All differentiated source terms still enter through \(S'\) and \(Q'\). If the original link dependence lies strictly between endpoint indices, differentiation of \(Q\) comes only from any active source columns that themselves depend on the link. Using a pivot chosen from the full matrix would lose this independence. The basis need only be fixed for the conditional one-link integral; none of these steps bounds the number of low exterior pairs or the cross-Gram against the physical current.

## Local sharpness of the derivative comparison

Even for a fixed nonzero exterior pivot, the comparison cost for a degree-one mark can grow with local heatbath stiffness. On \(SU(2)\cong S^3\) with coordinate \(u_0\) centered at the staple, use density \(e^{s u_0}\). Choose an augmented effective block of dimension two with upper entry \(u_1\), a transverse quaternion coordinate. Its undivided mark is \(\operatorname{Pf}(P_{\rm high})u_1\). Rotational invariance and the spherical gradient identity give
\[
\mathbb E_s |u_1|^2=\tfrac13\mathbb E_s(1-u_0^2),\qquad
\mathbb E_s |\nabla u_1|^2=1-\mathbb E_s |u_1|^2 .
\]
For \(s>0\), integration of the spherical divergence of \(e^{s u_0}\nabla u_0\) gives \(s\mathbb E_s(1-u_0^2)=3\mathbb E_s u_0\), hence the exact ratio of differentiated to undifferentiated squared norms equals \(s/\mathbb E_s u_0-1\). Since the probability of \(u_0\le1-\epsilon\) tends to zero by exponential tilting, this ratio is asymptotic to \(s\). Thus even one active source pair can saturate the local order-\(s^{-1}\) Poincaré gain; improved uniform suppression needs a relation between the actual paired marks, not merely the rank or bounded degree of each. The example is a conditional algebraic fixture, not a native Ward measure.
