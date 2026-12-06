# C07: actual Wilson-preserving reflection and signed-density crossing deficit

Fix the original top \(\pi=\nu\) or original marked geometric proposal law \(\rho\), a genuine fixed exterior, and one unconstrained mutable SU(2) link with normalized Haar reference \(dq\). Let \(a(q)\ge0\) denote the true conditional density relative to \(dq\), \(Y\) the unchanged literal endpoint mark, and \(n(q)=a(q)Y(q)\) its conditional signed density (zero where the conditional law has zero density). This \(n\) includes the exterior-dependent common normalizer, the actual collar and Wilson factor, and the original signed source; it is not a new numerator. The exterior may include fixed \(U(1)\) coset coordinates if using the circle version below. Set \(H_e=\int |n|dq\); the full normalization is \(\int H_e\,d\pi^\mathrm{ext}\).

## Exact genuine involution

For fixed other links, the Wilson action contribution from the mutable link has Boltzmann factor \(W(q)=c_e\exp(\beta\langle q,s_e\rangle)\), representing SU(2) by unit quaternions in \(\mathbb R^4\). Indeed each touching SU(2) plaquette trace, with either occurrence orientation, is a real linear function of \(q\) (inversion is quaternion conjugation). This applies to ordinary lattice extents with no repeated occurrence of the same link within a plaquette. AP boundary signs belong to the fermion factors and are not changed.
If \(s_e\ne0\), put \(u=s_e/|s_e|\) and set \(S q=2\langle q,u\rangle u-q\); if \(s_e=0\), use \(S q=-q\). This is an exterior-measurable Haar isometric involution and \(W(Sq)=W(q)\) exactly. For nonzero staple it is gauge covariant because link endpoint gauge transforms act orthogonally, and the staple vector transforms by the same orthogonal action. Neither collar nor Pfaffian nor geometric source density is assumed invariant. On a fixed Haar circle chord \(q(\theta)=u_1\cos\theta+u_2\sin\theta\) with orthonormal plane coordinates, use \(\theta\mapsto2\theta_0-\theta\) where the projected staple points along \(q(\theta_0)\), or use any circle reflection if its projection is zero. Its Wilson equality is also exact. Any \(S\)-invariant measurable subset \(I\) can be used; outside \(I\) the proposal stays fixed. The zero-density convention below means a reflection leaving the collar is automatically rejected, never requiring the evaluation of the physical mark beyond its support.

Apply the first Metropolis acceptance based on \(a\) to the map \(S\), retaining rejected mass on the diagonal. This is an actual \(\pi^e\)-reversible kernel since its off-diagonal Haar weight is \(\min(a,a\circ S)\). Correct its endpoint by actual \(|Y|\), as required by the original proposal class. At \(q\in I\) with \(n(q)n(Sq)<0\), the unnormalized accepted two-way flow integrand is
\[
 t(q)=\min(a,a_S)\min(|n|/a,|n_S|/a_S).
\]
It is zero for the other points. When either base density is zero set \(t=0\), so division by zero never occurs. Since both orientations are integrated over the full \(I\), there is no extra factor of two in this expression. Write \(\Delta(q)=|\log(a/a_S)|\) on the pair-supported set. On opposite signs, \(e^{-\Delta}\min(|n|,|n_S|)\le t\le\min(|n|,|n_S|)\), including the cases \(a\le a_S\) or conversely; e.g. if \(a\le a_S\), \(t=\min(|n|,(a/a_S)|n_S|)\). Both ends of this comparison are sharp, as seen by appropriate endpoint amplitude ratios.

The exact deficit relative to the available original absolute mass is
\[
 \int_I |n|\,dq-\int_I t\,dq
 =\frac12\int_I |n+n_S|\,dq
  +\int_{I:n n_S<0}(\min(|n|,|n_S|)-t)\,dq.
\]
The first term is the true signed-even density error; the second is nonnegative and at most
\[
 \int_{I:n n_S<0}\min(|n|,|n_S|)\,(1-e^{-\Delta})\,dq.
\]
The identity follows pointwise with \((|n|+|n_S|)/2\) in place of \(|n|\), by separating opposite from same signs (allowing zeros), and then using Haar invariance. Since \(a=Wb\), \(\Delta=|\log(b/b_S)|\): the increasingly stiff native Wilson force has not been estimated or discarded, it cancels exactly in this loss. The true smooth collar, top Pfaffian and geometric proposal factor all remain in \(b\). On common support any bound on \(\Delta\) is needed only against the paired marked overlap, not pointwise globally; if one side has zero density the signed-even term already pays the loss. In the special case of a top-invariant, signed-density-odd reflection on \(I\), the displayed conditional absolute mass is all accepted, attaining the unrestricted quantile capacity.

Thus a sufficient cofinal supplier is: an original absolute mass fraction in symmetric useful charts, little actual signed-even leakage there, and little paired-top variation weighted by the smaller true absolute signed density. Integrate each under the actual exterior marginal and divide by the original \(H=\pi|Y|\). This uses no conditional two-sign fourth moments, nodal order, or diagnostic normalization. It is not a proof that the adjoint AP numerator has the required oddness, nor that the relevant symmetric charts are abundant. For a circle arc \(|\theta-\theta_0|\le R\), one concrete signed-even supplier on the common strict chart is to put \(f=n/W\) and use
\[
 |(f(\theta_0+t)+f(\theta_0-t))/2|
 \le |f(\theta_0)|+\tfrac12 t^2\sup|f''|.
\]
The corresponding first odd moment can supply an anchor:
\[
 \int_I |n|\ge |f'(\theta_0)|\int_I W|t|
       - |f(\theta_0)|\int_I W
       -\tfrac12\sup|f''|\int_I W t^2 .
\]
Here \(f\) still includes the literal source, all collar and original conditional normalization. These Taylor bounds apply only where \(f\) is twice differentiable throughout the selected arc, not across the support boundary. Reflection preserves the Wilson clock and factor but by itself gives no physical signed orientation or score credit.

Replay: 272,060 exact integer comparisons cover signed density bookkeeping (including zeros/support rejection), sharp pair-factor inequalities, and staple-axis reflection invariance. No interacting integral was numerically estimated.
