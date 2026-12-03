# Full Pf orientation in the nonaligned pair: symmetry and a heavy-mass walk term

In the [polarized pair](RG_NONALIGNED_POLARIZED_NATIVE_PAIR_CONTACT.md), retain \(A=4e_0-e_1,\ B=3e_1-e_0\) but create the two staples summing to \(-e_0\) as the Cartan phases \(\pm2\pi/3\) in the \(e_0,e_1\) plane. Put them at opposite transverse \(e_2\)-neighbors of the second link; put the first link's \(-e_1\) staple on a different axis. Take the remaining exterior Cartan and identity away from the specified links. This does not change the pure conditional potential or its maximizing quaternions \(u_*=e_0,\ v_*=e_1\).

On plane variations \(u=\cos s+e_1\sin s,\ v=\sin t+e_1\cos t\), spatial reflection \(x_2\mapsto-x_2\) swaps the two special staples and conjugation by \(e_2\) inverts their Cartan phases back. In the adjoint the other \(\pm e_1\) choices are center-equivalent. The same transformation sends \((s,t)\mapsto(-s,-t)\) at the active links, up to harmless center signs, and implements similarity of the full Wilson operator with its spin reflection. At positive bare mass \(d>0\), the spatial-temporal Wilson part has nonnegative Hermitian part, so the real Pfaffian is nonzero and has its heavy-mass sign by continuity. Consequently the plane log-Pfaffian gradient entries \(g_s,g_t\) vanish **exactly** at the chart. This does not force the mixed Hessian to vanish.

To compute its first term at sufficiently heavy positive \(d\), write \(D=(d+4)(I-\kappa H)\), \(\kappa=(d+4)^{-1}\), with the eight directed \(r=1\) hops using the rank-two spin projectors and the AP convention. In the convergent small-\(\kappa\) expansion
\(\log\operatorname{Pf}=\mathrm{const}-\frac12\sum_{n\ge1}\kappa^n\operatorname{Tr}H^n/n\),
the first loop visiting both pivotal links is their shared plaquette. A length-four plaquette has spin trace \(-1/2\) for either orientation and contributes its four possible starting points in each orientation to the full trace. The mixed plaquette term is therefore \((\kappa^4/2)\operatorname{Tr}_{\rm adj}(u v^{-1})\). The adjoint Cartan character is \(1+2\cos(2(s+t-\pi/2))\), so its mixed derivative at the chart is \(8\). On an even periodic spatial lattice of size at least six (and AP time of size at least six), no closed walk of odd length five winds or contributes. It follows at fixed lattice/exterior that
\[
 H_{st}=4\kappa^4+O(\kappa^6),\qquad 
 \beta\operatorname{Cov}(s_{\rm scaled},t_{\rm scaled})
 =259/8712+H_{st}/12+o(1).
\]
This gives a strictly positive first leakage coefficient at sufficiently heavy **positive** mass, with the actual Pfaffian included. It is not uniform at \(d\sim\beta^{-1}\) or the required \(m=-1/2\); summing the heavy series outside its small-\(\kappa\) regime would be unjustified.

A uniform closed-walk remainder bound sharpens "sufficiently heavy." The two differentiated single-link hops \(H_s,H_t\) have squared Hilbert–Schmidt norms at most 32 each (two oriented blocks, rank-two spin and rank-two adjoint derivative of singular value 2), and \(\|H\|\le4\). The mixed derivative of the operator \(H\) itself is zero as the two links are independent. In the inverse expansion of the mixed log-Pfaffian trace, terms with total power \(r\) of \(H\) have at most \(r+1\) placements of the two differentiated factors. After the explicit length-four term and zero length-five term the tail is bounded by
\[
 16\kappa^2\sum_{r\ge4}(r+1)(4\kappa)^r
 =4096\kappa^6\frac{5-16\kappa}{(1-4\kappa)^2}.
\]
For \(d\ge4\) this is at most \(3/16\). Even ignoring the positive leading \(4\kappa^4\), the first covariance coefficient is \(\ge259/8712-1/64>0\), now with all full native fermion hopping terms included in that positive-mass regime.
