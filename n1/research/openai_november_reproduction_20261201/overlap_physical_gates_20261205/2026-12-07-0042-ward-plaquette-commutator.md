# Ward: a gauge-invariant plaquette-commutator witness on the same physical chart

Take the actual two small separated same-direction variable links of the pinned flat-exterior AP chart from 23:42 and 00:12, with disjoint touching plaquettes. For each variable link choose an oriented plaquette containing it once positively, based at its initial vertex \(x_i\), and not containing the other variable link. Write \(P_i=U_i S_i\) where \(S_i\) is the product of the remaining three fixed links from the terminal vertex back to \(x_i\). Choose a common root \(z\) and paths giving \(W_i\) from \(x_i\)'s gauge frame to the root gauge frame; use only exterior links. These paths exist in the rectangular torus upon removing two separated links. In the identity frame \(W_i=S_i=I\), so \(P_1=\exp(u\cdot T)\), \(P_2=\exp(v\cdot T)\) with \(T_a=-i\sigma_a/2\).

Based transported loops \(\mathcal P_i=W_iP_iW_i^{-1}\) conjugate simultaneously by \(g_z\) under every periodic site gauge transformation (which leaves the AP spin structure unchanged). Use the exact polynomial-in-loop-matrices anti-Hermitian parts
\[
 L_i=\tfrac12(\mathcal P_i-\mathcal P_i^\dagger)\in\mathfrak{su}(2).
\]
For small coordinates, in the root frame \(L_1=s(|u|)u\cdot T,\ L_2=s(|v|)v\cdot T\), where \(s(r)=2\sin(r/2)/r,\ s(0)=1\). Consequently \([L_1,L_2]\) is the vector \(s(|u|)s(|v|)(u\times v)\), without any logarithm or projection denominator in the spectator. The logarithms used in defining the existing tangent can now be logarithms of the intrinsic transported loops. Set \(\dot u=(u-v)/2,\ \dot v=(v-u)/2\), then \(\dot U_i=W_i^{-1}(d\exp_{u_i}\dot u_i)W_iS_i^{-1}\), with all exterior links fixed. This is exactly the compensated tangent of 00:12 in the pinned frame, and covaries correctly at both link endpoints. No gauge fixing is performed on the integration measure.

The free AP reference for the **same literal dressed jet** is recovered intrinsically on the gauge orbit of the chart by resetting \(U_i\) to \(S_i^{-1}\), which sets both \(P_i\) to identity. This reset commutes with periodic gauge transformations and, on this orbit, produces the gauge transform of the pinned identity exterior on the entire torus. To take its external AP momentum or bounded free wave readout in the common root frame, transport the spin/color test field using any paths in that reference. On this flat-trivial reference the gauge transport is path-independent; the antiperiodic wave sign remains the fixed spin structure. The true Wilson sign/resolvent, reference free inverse and dressed differentiated mark all transform by the same conjugations. Therefore the spin-selected color vector \(j_{\mathrm{full}}\) from the antisymmetric adjoint block transforms by \(\operatorname{Ad}g_z\). The scalar using the Euclidean Lie-algebra pairing,
\[
 \mathcal W(U)=\langle j_{\mathrm{full}},[L_1,L_2]\rangle ,
\]
is exactly gauge invariant on the orbit of the pinned chart. This construction also clarifies that merely quoting gauge covariance of the true kernel while leaving the reference and readout fixed would not suffice.

By the 00:12 finite-cutoff, finite-mass color stabilizer identity, each isolated same-history contribution to \(j_{\mathrm{full}}\) lies in the span of \(u,v\), after the compensated tangent. Thus \(\mathcal W=s(|u|)s(|v|)(u\times v)\cdot j_{\mathrm{mix}}\) exactly, while the observable itself requires only the actual paired history and the fixed free reference, not the two isolated auxiliary endpoints. Since \(s(|u|)s(|v|)=1+O(|u|^2+|v|^2)\), the extra contribution after expectation is \(O(\beta^{-3}R^{-3})\) by the same-chart anchored mixed \(O(R^{-3}|(u,v)|^2)\) bound (with the already stated finite AP/m errors) and the true chart sixth moment. Hence for \(1\ll R\ll N,\ |m|=O(N^{-1})\),
\[
 \mathbb E_{\rm true}\mathcal W
 =-\frac{2}{3\pi^2 M\beta^2 R^3}
  [1+O(R^{-1}+|m|R+(R/N)^3+\beta^{-1})].
\]
All expectations are those of the original chart; using the gauge-covariant expression leaves each value unchanged there. No weighting or distribution of its gauge orbit has been assumed.

This is a polynomial loop spectator multiplying the already specified compensated dressed readout, not a proof that the unchanged canonical signed Ward row contains it. Its transport includes a connecting exterior path: independently rotating two separated disjoint neighborhoods would forbid contracting their nontrivial adjoint colors using a product of purely local scalar factors with no bridge, since an adjoint has no invariant linear vector. If the exterior is not in the trivial flat gauge orbit, the invariant loop words still exist, but the reset reference need not be free and the original isolated color selection does not transfer. No ambient or scoring claim.

## A holonomy-polynomial tangent as well

One may remove the loop logarithms from the tangent without changing the leading witness or the exact isolated-color cancellation. Put \(\Omega_1=(L_1-L_2)/2,\ \Omega_2=-\Omega_1\), and prescribe
\[
 \dot{\mathcal P}_i=\tfrac12(\Omega_i\mathcal P_i+\mathcal P_i\Omega_i),\qquad
 \dot U_i=W_i^{-1}\dot{\mathcal P}_iW_i S_i^{-1}.
\]
This is a genuine SU(2) tangent because \(\dot{\mathcal P}_i\mathcal P_i^{-1}=(\Omega_i+\operatorname{Ad}_{\mathcal P_i}\Omega_i)/2\) belongs to its Lie algebra. In chart logarithm coordinates its exact value is \(f(\operatorname{ad}u_i)\Omega_i\), \(f(z)=(z/2)\coth(z/2)\), by the differential of exp. The analytic function f is even, and even powers of cross product with \(u_i\) preserve the span of \(u,v\). Thus the two isolated color derivatives are still annihilated exactly, including at finite AP cutoff/mass. Since \(f(z)=1+O(z^2)\) and \(s(r)=1+O(r^2)\), this variation differs from the original compensated variation by \(O(|(u,v)|^3)\). The anchored mixed derivative is \(O(R^{-3}|(u,v)|)\), so the change in witness is \(O(R^{-3}|(u,v)|^6)\); the actual chart sixth moment gives \(O(\beta^{-3}R^{-3})\), preserving the signed leading coefficient.

For SU(2), \(L_i=\mathcal P_i-\tfrac12\operatorname{Tr}(\mathcal P_i)I\). In particular \([L_1,L_2]=\mathcal P_1\mathcal P_2-\mathcal P_2\mathcal P_1\) is literally the difference of the two products of based Wilson loops. The preceding observable can equivalently use \(-2\operatorname{Tr}_F((j_{\rm full}\cdot T)[\mathcal P_1,\mathcal P_2])\). Only the dressed fermion mark and its fixed reference remain non-polynomial; both the selected tangent and its gauge spectator are explicit holonomy polynomials in this construction.
