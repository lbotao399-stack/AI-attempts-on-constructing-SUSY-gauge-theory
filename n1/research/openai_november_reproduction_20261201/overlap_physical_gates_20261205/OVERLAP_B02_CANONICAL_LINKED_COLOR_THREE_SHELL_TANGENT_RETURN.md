# Canonical \(2^3\) AP linked-color block: exact cancellation of the mean drift and three covariance-shell returns

This note reduces the actual leading small-cut-deviation correction at the nominated identity half pair of the canonical hard-collar \(2^3\times T\) overlap lattice. It does not assign a sign to the active linked-color Gram. Keep original massless donor normalization, actual AP seam, full supported \(W_\beta=w\cdot\mathrm{Wilson}\), both genuine compact cut sheets, average over their exact law, and all ordered same-half active contacts. The expansion here is in actual cut deviations at fixed cutoff; it is **not** a quantum two-loop approximation.

## True anchor and shape variables and their exact conditional symmetries

For sheet \(j=0,1\), let \(O_{j,x}=\operatorname{Ad}g_{j,x}\) at spatial site \(x\), \(A_j=\mathrm{pol}(\frac18\sum_x O_{j,x})\) its barycenter rotation, and \(K_{j,x}=A_j^T O_{j,x}\). All actual collar configurations admit this positive-determinant polar. Put
\[
 Z_{j,x}=(K_{j,x}-K_{j,x}^T)/2,\qquad
 N_{j,x}=(K_{j,x}+K_{j,x}^T)/2-I
   =-\tfrac12(K_{j,x}-I)^T(K_{j,x}-I).
\]
Then \(\sum_x Z_{j,x}=0\) exactly by positivity and symmetry of the polar mean. For \(d=41/1600\) we have \(\|Z_{j,x}\|\le d\) and \(\|N_{j,x}\|\le d^2/2\), uniformly over the full actual cut law.

The full law at nominal identity halves is the product of the two identical independent sheet Gibbs weights on the original SU(2) links. On each sheet it is invariant under independent common left/right rotations. Under common left action \(A_j\) transforms by left multiplication and \(K\) is unchanged; hence \(A_j\) is Haar and independent of the whole shape. Under common right action the shape conjugates by that rotation, so its law is adjoint-conjugation invariant. Cubic spatial coordinate permutations and translations preserve this same true law and its shape. These arguments work after pushforward to SO(3); they do not replace any \(W_\beta\) factor by an ad hoc cutoff. Thus, expanding \(Z_{j,x}=\sum_a z_{j,a}(x)L_a\) in the normalized three standard real skew generators, one has exactly
\[
 \mathbb E[z_{j,a}(x)\mid A_0,A_1]=0,\qquad
 \mathbb E[z_{j,a}(x)z_{j,b}(y)\mid A_0,A_1]=\delta_{ab}\,C(x-y).
\]
The zero first moment follows from conjugation invariance (also translation invariance and \(\sum Z=0\)); the covariance uses uniqueness of the invariant bilinear tensor on the irreducible adjoint. Residuals of different sheets are independent conditional on both anchors. \(C\) is the actual covariance of the full Wilson/collar shape, has zero constant Fourier mode, and its Fourier eigenvalues are nonnegative; they coincide on cubic shells. There are precisely three nonzero spatial Fourier shells on the two-cube, indexed by \(b=2,4,6\), with multiplicities \(3,3,1\). The two sheets have the same covariance function after orienting both from negative to positive, since inverse and conjugation preserve their central relative weight. No value, lower bound, or asymptotic dominance for these three scalar shell weights is assumed.

## The projected direct normal drift vanishes pointwise, not only after averaging

Let \(H_*\) be the flat-anchor Hermitian Wilson kernel, \(P_0\) the spatial-constant projector, \(Q_0=1-P_0\), and \(\Delta=E_Z+E_N\) the true Wilson kernel perturbation from the skew and normal pieces of the two actual sheets; \(E_Z,E_N\) are linear stencil images of the corresponding link deviations with the original adjoints and AP signs. \(P_0E_ZP_0=0\) pointwise. The projected mean link \(P_0 O_j P_0=A_j S_j\), \(S_j=(M_j^TM_j)^{1/2}>0\), is a genuine positive weighted rotation, where \(M_j=\frac18\sum_x O_{j,x}\). Along the compressed interpolation \(S_j(s)=(1-s)I+sS_j\), \(P_0 X(s)P_0\) in each temporal chirality is exactly the original anchored unitary single-step AP shift multiplied by a positive block diagonal weight on its source sites (for the reverse oriented shift put the conjugated positive factor on the source). Its polar is **constant** for \(0\le s\le1\). Consequently the entire \(P_0\)-sandwiched first divided-difference term in the matrix-sign expansion vanishes for \(E_N\) as well. This identifies an exact cancellation of the quadratic-in-size drift that the norm-only projected estimate would count. It is not a statement that the full compressed true overlap is the same as the overlap of the compressed Wilson kernel; excursions into \(Q_0\) are retained explicitly.

With \(R_*=(H_*-it)^{-1}\), \(R_0=P_0R_*P_0\), \(R_Q=Q_0R_*Q_0\), the projected actual correction has leading kernel
\[
 P_0(D-D_*)P_0
  = \frac{\kappa\Gamma}{\pi}\int_{\mathbb R}
       R_0 P_0E_ZQ_0 R_Q Q_0E_ZP_0 R_0\,dt +\mathcal R .
\]
This follows by the exact sign resolvent expansion, using \(P_0E_ZP_0=0\) and the preceding weighted-shift first derivative. For example \(\|\mathcal R\|\le \kappa d^3[(1-d)^{-1}+1+d/4]\) follows from the cubic resolvent remainder, replacing \(E_Z+E_N\) in the quadratic term by \(E_Z\), \(\|R_*\|\le(1+t^2)^{-1/2}\), and \(\int (1+t^2)^{-3/2}dt/\pi<1\). The expansion is the exact true operator at each admitted field with a deterministic remainder; it does not vary the actual shape law.

Conditioning on the two anchors now kills every mixed two-different-sheet tangent term exactly, because the two shapes are independent and their linear tangents have zero conditional means. A same-sheet contribution is consequently the contraction of its true scalar covariance \(C(x-y)\delta_{ab}\) against the flat \(Q_0\) return in the displayed operator. Since the flat reference is spatially translation invariant, Fourier diagonalization leaves only the three scalar covariance shell numbers. \(X_Q\) in shell \(b\) is the flat time-symbol \(b-S^{\pm}\), with the literal anchor holonomy and AP sign. For color algebra the full generator contraction can be reduced by
\[
 \sum_{a=1}^3 L_a M L_a=M^T-\operatorname{tr}(M)I
\]
on the adjoint color representation; this comes directly from the epsilon tensor and remains true for complex \(M\). These identities retain how a same-sheet insertion can return after traversing the far cut; there is no claim that a single-sheet tangent return is local to that sheet or that its relative holonomy drops out.

## Leading ordered linked Gram is a 3-parameter finite matrix problem

Use the exact exterior-product parametrization of the true active \(224\) sector after subtracting only free same-half contacts. At the flat anchors the true contacts in this active basis vanish and the mixed block is the direct pair of color transports. Its independent anchor average annihilates the linked-color \(160\) sector. At first order in the **projected overlap correction**, differentiate the ordered exterior Wick identity: insert \(P_0(D-D_*)P_0\) once in the mixed compound, or once in either true same-half contact exponential. This includes mismatched omitted degrees through the contact terms rather than treating the mixed compound alone as the Gram. Since the projected correction is \(O(d^2)\), contributions from two of these insertions are \(O(d^4)\) on the fixed finite 224-dimensional algebra. Thus every linked-sector or linked-to-positive matrix element has a leading \(O(d^2)\) term which is linear in the three nonnegative *actual* shell weights \(\widehat C(2),\widehat C(4),\widehat C(6)\), with an explicit \(O(d^3)\) remainder from the operator bound and finite polynomial contractions. Fermion gamma, spin, orientation and fixed positive degree scaling are carried through the same reflection factors as in the exact active Gram note.

The response matrix for each shell can be computed entirely from a flat temporal finite problem with both AP crossings. The two Haar barycenters reduce by global half-frame changes to \(A_0=I\) and one Haar relative SO(3) rotation \(G\). For common-color invariant tensors the residual integrand is invariant under conjugation of \(G\), so its remaining anchor integral can use the rotation angle \(\theta\in[0,\pi]\) with density \(2\sin^2(\theta/2)/\pi\). For shell \(b\), \(X_Q^\dagger X_Q=b^2+1-b(S+S^\dagger)\); diagonalizing the temporal shift with eigenvalues \(e^{ip}\) runs over the appropriate true AP holonomy-shifted frequencies and preserves both seams. This specifies the three finite response matrices without a full cut-shape integration; evaluating their sign in the \(160\)-sector or controlling higher orders when the leading matrix is degenerate remains open. Neither nonnegative covariance shell numbers nor resolvent denominators alone prove the sign of the Hermitian response. The prior exponential absolute bound remains independent evidence, not a sign on this leading coefficient. No B02 or score claim.

The exact verifier checks 666 integer identities for the adjoint generator return contraction, three nonnegative covariance shells with null constant mode, and the positive weighted-shift polar identity. These tests certify the algebraic reductions, not a physical linked Gram sign.
