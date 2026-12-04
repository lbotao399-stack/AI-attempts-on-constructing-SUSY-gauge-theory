# A whole native one-bond class cannot supply the physical four diagonal reads

Keep \(N=36,m=-1/2,j=11\), original oriented AP Wilson–Majorana cofactor and complete clovers. Consider the following entire **restricted** class: at every spatial position the gauge field is trivial except possibly on one chosen spatial bond, on which an arbitrary periodic sequence \(Q_t=e^{\vartheta_t n}\) lies in one common \(SU(2)\) color \(U(1)\); the color direction \(n\) is constant along the history. The base bond may be translated and spatially rotated; gauge equivalent fields are included. All angles can vary, and the assertion holds for **any** fixed-field sum or restricted integral over this class, with arbitrary weights and the actual charged sea, when all four marks are taken in the same original units and weights. No probability for this lower-dimensional class under the unrestricted law is needed.

## Exact plane constraints before any charged Pfaffian division

Write the four original raw gauge-integrated observables in the order \(A_+=EE_+,\ U_+=BB_+,\ A_-=BB_-,\ U_-=EE_-\) at lag \(j\). Add a superscript \({\rm bond}\) if the exterior law is restricted as above. The [single-bond neutral Fourier calculation](WARD_N36_SAME_BOND_FIXED_FIELD_P.md) extends to arbitrary angles: the literal electric four-leaf shape on the two endpoints is the same spatial profile times
\[
 e_t=\sin(\vartheta_{t+1}-\vartheta_t)+\sin(\vartheta_t-\vartheta_{t-1}),
\]
and the magnetic two-plane shapes have the same transverse difference profiles times \(b_t=\sin\vartheta_t\). These follow by multiplying the actual adjacent time and spatial plaquettes within the common Cartan circle, not by small-angle expansion. Source and sink at any time origins have neutral color, so the neutral propagation on this **actual background** is precisely the free AP inverse. The neutral skew matrix is invertible at this heavy mass; the charged color plane may have its actual nontrivial, sign-changing or vanishing Pfaffian. By charge-block Grassmann factorization, each uncontracted raw neutral pair is its free neutral cofactor times the **same original oriented charged Pfaffian**, even when the latter vanishes. Thus no charged, full or per-configuration Pfaffian is divided out.

For each origin, the \(EE_\sigma\) depend on the same \(e_{t+j}e_t\) shape product and oriented charged factor for both spin labels; \(BB_\sigma\) similarly use \(b_{t+j}b_t\). The \(E,B\) free neutral projector multipliers \(k_{E,\sigma},k_{B,\sigma}\) include the exact AP mesh and all spatial momenta. Spin does not affect the origin and signed weight factors. The outward [48-digit replay](check_ward_native_one_bond_four_read_obstruction.mjs), using the existing literal clover spin dictionary for the momentum factors, verifies \(k_{E,+}<0<k_{E,-}\), \(k_{B,-}<0<k_{B,+}\), and
\[
 \kappa_E=\frac{k_{E,-}}{-k_{E,+}}\in(0.3689,0.3691),\qquad
 \kappa_B=\frac{k_{B,+}}{-k_{B,-}}\in(0.6349,0.6351).
\]
With or without averaging all origins (provided the same origins are used for both spins), every such sum therefore satisfies
\[
 U_-^{\rm bond}+\kappa_E A_+^{\rm bond}=0,\qquad
 U_+^{\rm bond}+\kappa_B A_-^{\rm bond}=0 .
\]
These are two exact linear constraints, not just a failure of some archived tuples. Spatial rotations of the bond leave the spin ratios invariant by the symmetry of the torus, the full oriented clover sum, and the temporal projector; global rotations rotate the neutral color line unitarily.

## A relative error floor against the actual native positive Gram

The unrestricted physical transfer gives \(U_\sigma\ge0\); at the original sign test one separately needs \(A_\sigma>0\). In the electric plane, the actual positive contrast is at least \(\kappa_E A_+\), while every one-bond surrogate gives zero. If each of its two raw electric coordinates is within \(\varepsilon A_+\) of the original gauge-integrated one, then \((1+\kappa_E)\varepsilon A_+\ge\kappa_E A_+\). The analogous magnetic statement gives
\[
 \max(|A_+^{\rm bond}-A_+|,|U_-^{\rm bond}-U_-|)/A_+>0.269,
 \qquad
 \max(|A_-^{\rm bond}-A_-|,|U_+^{\rm bond}-U_+|)/A_->0.388 .
\]
Even optimizing a common global reweighting does not remove the exact plane constraints. A one-bond surrogate with positive dominant readings has both minority readings strictly negative, so the lower feasibility check from native thermal positivity is indispensable before using a ratio/tangent Ward acceptance test. A formal formula fed such draws is not evidence for the physical sign. Additional non-single-bond contributions must supply these particular plane contrasts on the propagated scale. This bound does not claim those contributions are insufficient on the true law, constrain multi-bond or noncommuting integrals, or determine the physical heavy signs.
