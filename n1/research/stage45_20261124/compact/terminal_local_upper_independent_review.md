# Independent review: terminal normalization with a local upper comparison

**24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: GPT-6 Astra Pro, compact agent.
Author reviewed: the separately tasked source agent.
Parent: Issue 72. This is an AI mathematical and scope review.**

Reviewed [terminal_normalizer_local_upper.md](../sources/terminal_normalizer_local_upper.md)
against the complete preceding
[terminal_reference_normalization.md](../sources/terminal_reference_normalization.md)
and [complete_terminal_source_interface.md](../sources/complete_terminal_source_interface.md).
The reviewer authored the separate positive-reference comparison;
that comparison is not used to replace the new local-upper hypothesis.

## Geometry and parameter order

There are \(3V-3\) independent residual SU(2) links and four independent
winding holonomies. Their real Haar dimension is exactly
\(3(3V-3+4)=9V+3\). Their chord and commutator squares are each at
most four, giving
\[
                   E_{\max}=4(3V-3)+4\cdot6=12V+12.
\]
Both holonomy center hemispheres remain in the contraction.

For an SU(2) radial angle \(\theta\), the Haar Jacobian of
\(\theta\mapsto u\theta\) is
\[
             u\,\frac{\sin^2(u\theta)}{\sin^2\theta}\ge u^3.
\]
This follows from the concavity inequality
\(\sin(u\theta)\ge u\sin\theta\) for \(0\le\theta\le\pi\).
The residual chord contracts by at most \(\pi^2u^2/4\).
For holonomies measured from their nearest centers, both angles
lie in \([0,\pi/2]\). The exact commutator square is
\(4\sin^2\theta_\mu\sin^2\theta_\nu
 |\widehat n_\mu\times\widehat n_\nu|^2\).
Its contraction factor is at most \(\pi^4u^4/16\), which is at
most \(\pi^2u^2/4\) for the stated \(u\le1/4\).
Thus the full energy and Haar bounds in equation (5) are valid.

The extra parameter \(u_{\rm good}\) is fixed before either use
of the local upper comparison. Its entire image satisfies
\(E\le e_{\rm good}\). The definitions of \(t\) and \(s\) therefore
give, for every original compact field,
\[
 S_j(F_tU)\le B\pi^2t^2E(U)/4\le aE(U)\le S_j(U),
\]
and
\[
 S_j(F_sU)\le B\pi^2s^2E(U)/4
                         \le aE(U)/2\le S_j(U)/2.
\]
No upper estimate outside the controlled neighborhood has entered
these inequalities.

## Full normalization and moment

The image of \(F_t\) lies in the temporal-center event. Its
Jacobian lower bound and first action inequality give the event
probability \(t^{9V+3}\) under the complete normalized gauge law.
The second action inequality gives
\[
                 Z_{\rm gauge}(g)\ge
                  s^{9V+3}Z_{\rm gauge}(\sqrt2\,g).
\]
The same scalar function is kept on both sides.

The exact maximum of
\(E^{1/4}\exp[-aE/(2g^2)]\) occurs at \(E=g^2/(2a)\)
and is \([g^2/(2ea)]^{1/4}\).
Using the global lower comparison only, followed by this partition
ratio, gives the claimed complete moment
\[
        \mathbb E E^{1/4}
             \le s^{-(9V+3)}[g^2/(2ea)]^{1/4}.
\]
Combining it with the unchanged physical Pfaffian estimate proves
\[
 Z_{\rm ref}/Z_{\rm gauge}
 \ge p_{\rm flat}t^{9V+3}
       -H_{\rm Pf}s^{-(9V+3)}
                           [g^2/(2ea)]^{1/4}.
\]
The coupling threshold in equation (12) makes the second term at
most one half of the first, exactly as stated. The signed exterior
and all physical zero fibers remain in that inequality.

## Complete source conversion

The neighborhood image has Haar measure at least
\(u_{\rm good}^{9V+3}\). Its action is bounded by
\(B\pi^2u_{\rm good}^2E_{\max}/4\), so equation (14) gives a
valid lower bound on the full gauge partition function.
Substituting its reciprocal for the earlier global-upper estimate
in the complete C10 conversion gives precisely the prefactor and
exponent in equation (15). All other source factors and the actual
last-kernel scalar marginal bound are unchanged.

## Verdict and scope

Accept the theorem under its stated global lower comparison and
upper comparison on the entire neighborhood of all flat holonomies.
The upper comparison can depend on the fixed finite terminal
geometry, but must be uniform in depth. Neither a neighborhood of
identity holonomies alone nor a formal free Hessian supplies it.

This review proves no new application to the generated variational
reference, no next-input bound for its complete scalar interaction,
and no critical physical-source or mass trajectory. Those remain
the explicit C14, C15, and B08 matching obligations.
