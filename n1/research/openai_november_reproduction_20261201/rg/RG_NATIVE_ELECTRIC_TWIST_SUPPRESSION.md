# Electric wrapping flux via the genuine AP center twist

On the original \(4d\ SU(2)\) Wilson--Majorana AP lattice at \(\beta=4\log N\), restrict to a strict mass strip admitted by UNIFORM_DEEP_ANGULAR_SIGN_RESTORATION. Write \(G_\eta(c)\) for closed preferred plaquette signs of class \(\eta\ne0\) with all \(|\kappa_p|\ge c>1/10\). Fix an actual closed twist cochain of this class. The twisted Wilson action replaces each plaquette weight \(\exp(\beta\,\kappa_p(d\epsilon)_p)\) by \(\exp(\beta\,\eta_p\kappa_p(d\epsilon)_p)\), preserving all constants and normalized Haar. The original adjoint Wilson operator is unchanged.

## Fiber comparison costs area, not volume

At a fixed adjoint history in \(G_\eta(c)\) the twisted preferred sheet is exact. Both conditional center sums have the **same** projectively maximal normalization and common coset cardinality. The twisted sum in these units is at least one, whereas the original wrapping sum is at most
\[
 r_{N,c}:=e^B\frac{6N^4}{400}\frac{(400e^{-2\beta c})^{N^2}}{1-400e^{-2\beta c}},
 \qquad \log r_{N,c}=-8cN^2\log N+O(N^2).
\]
This is the previous connected wrapping-component bound and applies when \(400e^{-2\beta c}<1\). Therefore, for any shared center-blind positive density factor, \(Z_{0,+}(G_\eta(c))\le r_{N,c}Z_{\eta,+}\). No signed Pfaffian is presumed nonnegative in this step.

## Control the real twisted partition

For \(\eta=[dt]\wedge\xi\) with a spatial center class \(\xi\), put the twist entirely at the original time cut. Multiplying spatial links there by a spatial center cocycle leaves all spatial plaquettes and the adjoint matter variables invariant. It induces a unitary involution \(\mathcal U_\xi\) on the actual gauge-projected AP thermal Hilbert space; the cut modifies the selected temporal plaquettes without changing the AP fermion trace. Thus the **unblocked physical** partition satisfies
\[
 Z_{\eta,\mathrm{phys}}=\mathrm{Tr}(T^N\mathcal U_\xi),\qquad
 |Z_{\eta,\mathrm{phys}}|\le\mathrm{Tr}T^N=Z_{0,\mathrm{phys}}
\]
by positivity of the original transfer. If an actual tester has an analogous representation with the same positive trace-class operator \(D\) replacing \(T^N\), that particular tester gets the same inequality; generic tilted primitive testers need not.

The unblocked angular sign restoration is uniform under this fixed center twist. Its no-lift proof needs the original adjoint Neumann-box forms and heat bound (unchanged), and the one-link staple estimate (8) of the source spacetime forest argument. A fixed plaquette sign only changes signs of corresponding staple summands: the exact Haar condition is still \(e^{h\cdot q}\) with \(\|h\|\le6\beta\). That bound is uniform over staple length and orientation, including cancellation. The twisted gauge law retains vertex gauge invariance for the gauge-marginal forest argument; alternatively use the independent sphere-direction conditional proof. Forced angular bounds, the resulting uniform bad-box tails, and the undivided angular restoration expansion thus keep the same estimates at either twist. In particular \(Z_{\eta,\mathrm{phys}}>0\) and \({Z_{\eta,+}}/{Z_{\eta,\mathrm{phys}}}=1+O(e^{-c'\beta^2})\), where \(+\) is the **unblocked positive angular** law. Its flags and positive Pfaffian are center blind. The actual law consequently has
\[
 \mu_{0,+}(G_\eta(c))\le (1+O(e^{-c'\beta^2}))r_{N,c}.
\]
The seven electric classes cost only a fixed union factor. For the corresponding original signed normalized bounded-event mark, restoration adds \(O(e^{-c'\beta^2})\) and therefore does not promise error relative to the much smaller rare-event scale.

## Actual deep retained-zero extension

The deep retained-zero partition is **not** a physical transfer trace. Instead compare its positive fine-angle density against the unblocked positive angular density times the same normalized conditional primitive kernels. Insert the true terminal lift \(L^{-1}Q^\mathsf Tc_L^{-1}Q\) and determinant contact block by block. Every hybrid remains in the same fine lower form. The existing normalized terminal-row heat estimate and determinant lemma bound the log weight cost per block by \(C\log(2+L+\beta L^3/N^4)\), including bounded log contact. Hence after normalization the deep-to-unblocked positive ratio is at most \(e^{2K_L}\) with \(K_L\le C(N/L)^4\log(2+L)\). This estimate keeps the same fine flags and genuine normalized primitive seeds; it does not require the retained lift itself to be center blind. The deep angular probability at depth satisfying \(L/\sqrt N\to\infty\) therefore still has \(\exp[-8cN^2\log N+o(N^2\log N)]\) suppression, since \(K_L=o(N^2\log N)\). A compact admissible mass tilt has the prior separate heat-diagonal weight cost \(e^{O(a\|v\|_1)}\) before normalization; it does not require treating the nonconstant profile as a uniform transfer trace. General tester weights, including swapped replicas, need their own normalization comparison.

Low plaquette magnitude and local nonclosure are separate. A class with nonzero spatial component cannot generally be realized by one original time-cut insertion; rotating the AP direction is not a fix. Shallow directions in the retained calendar need a sharpened comparison. No score or tuned trajectory follows.
