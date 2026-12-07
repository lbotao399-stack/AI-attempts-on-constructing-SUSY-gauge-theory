# Ward: exact contact-realizable two-line completion and its selected native remainder

Take the 00:42/01:12 true regular two-link conditional chart with positive Wilson–Haar/collar and physical oriented Pfaffian, for literal \(D_m=m+(1-m)D,\ |m|\lesssim N^{-1}\). Choose \(\mu\) spatial for the two links and their separation \(R e_\nu\) in a **distinct spatial** direction \(\nu\), \(1\ll R\ll N\). This choice is needed for an exact finite AP spatial reflection test below; no temporal-slice canonical mass prescription is substituted. Keep the spin structure and even N. Choose the plaquettes and reference tree for the source and spectator so that all their fixed paths avoid the two entire parallel \(\mu\)-lines (except for the positive active edge in its own selected plaquette). This is possible: take the opposite oriented plaquette edge on a third line in a transverse direction distinct from the separation, and the graph obtained by removing these two lines' \(\mu\)-edges stays connected, since every site can detour to an intact parallel line. A reference built from the exterior tree equals the original flat-trivial reference on this gauge orbit, and none of the added directions differentiates it.

## An exact bounded completion of the contact direction

Consider one line, based at its active site, with \(P_0=1,\ P_{n+1}=P_nU_n,\ H=P_N\). Let \(\Omega\) be its signed compensated plaquette generator from 00:42, brought into the line root frame by the fixed exterior transport. In that frame use the root-transported velocities
\[
 B'_0=\tfrac12(1+\operatorname{Ad}H)\Omega,\qquad
 B'_n=-\frac{(-1)^n}{N-1}\operatorname{Ad}H\,\Omega,\quad 1\le n<N,\qquad
 B_n=\operatorname{Ad}(P_n^{-1})B'_n.
\]
These formulas are smooth in every link even at trivial holonomy, are gauge covariant, and require no inverse of \(1-\operatorname{Ad}H\). On the original chart \(U_n=1\) for \(n\ge1\) in the fixed identity reference frame; hence \(B_0\) is exactly the prescribed symmetric plaquette tangent and the actual leaked velocities there are \(-(-1)^n\Omega/(N-1)\). In the Cartan direction fixed by H, each leak is the unique minimum-norm distribution of the alternating constraint for the prescribed target component: its absolute \(\ell^2\) norm is \(|\alpha|/\sqrt{N-1}\) and its \(\ell^1\) norm is \(|\alpha|\), matching the lower bounds of 01:12. Non-Cartan leakage is a bounded smooth choice, not claimed minimal in those directions.

Define \(z_0=\Omega/2,\ z_{n+1}=B'_n-z_n,\ k_n=\operatorname{Ad}(P_n^{-1})z_n\). Since
\[
 \sum_{n=0}^{N-1}(-1)^n B'_n=\tfrac12(1-\operatorname{Ad}H)\Omega,
\]
the recurrence gives \(z_N=\operatorname{Ad}H z_0\), periodic \(k_n\), and exact \(B_n=k_n+\operatorname{Ad}U_n\,k_{n+1}\). All \(k_n\) are uniformly \(O(|\Omega|)\), by the partial alternating sums of the displayed coefficients. This is the actual one-gluino-contact gauge component of \(Q_\xi\) for the selected direction: use site-supported spin basis choices for \(\xi\) and full fermion derivatives, and contract the \(\gamma_\lambda\) appearing at that site with \(\gamma_\mu\) via \(\operatorname{tr}(\gamma_\mu\gamma_\lambda)/4=\delta_{\mu\lambda}\); absorb \(g/2\) and the nonsingular charge \(C\) in the row coefficients. Thus no gauge components in other orientations are forced by the spin sum. For a gauge-dependent test row h, the full graded operator identity is
\(\{h\partial_\lambda,Q_\xi\}=h\{\partial_\lambda,Q_\xi\}+(Q_\xi h)\partial_\lambda\).
The last fermionic derivative is the exact vertical row contact, so isolating the displayed gauge component means keeping that term on the other side, not dropping it from the supersymmetric identity. This construction identifies an allowed gauge component of actual contacts, not a single unchanged \(Q_\xi\) insertion.

## Same-history selected kinetic leakage estimate

Retain the true source normalization and projector from 01:12, with spatially constant external test and original bounded AP temporal wave, and select the coefficient of \(\gamma_\mu\gamma_\nu\gamma_\mu=-\gamma_\nu\). At the common time slice a choice of AP cosine equal to one there gives the established local zero-momentum limit; translating or reflecting in the spatial \(\nu\) direction fixes these external test profiles exactly. For a leak at \(n\) on line 1, reset the remote active link on line 2 to identity **only for the comparison** and hold the actual prescribed leak direction fixed as the argument of the kernel derivative. The entire remaining gauge history and directional insertion lie on line 1. Reflection of the spatial coordinate \(\nu\) around that line fixes them and the AP boundary; the spin implementation may be taken to conjugate \(\gamma_\nu\) to \(-\gamma_\nu\) and all other \(\gamma\)'s to themselves (use the Pin action of \(\gamma_5\gamma_\nu\)). The literal Wilson polar/overlap operator, its source reference and the differentiated dressed inverse are equivariant. Therefore the \(-\gamma_\nu\) readout of this same-line derivative is exactly zero, with no approximation in N, mass, or color. In the actual observable the remote link is not reset.

Uniformly in n, the difference due to the remote link has one of two routed anchored paths, bounded by
\[
 C|\Omega|\,|v|\left[(1+d(n,y))^{-3}
       +(1+d(n,x))^{-3}(1+R)^{-3}\right]
\]
for the derivative with direction \(\Omega\) before the coefficient \(1/(N-1)\). Here y is the other active link and x is the root active link. Indeed temporarily use three anchors (the active two and the single differentiated link n) to bound a given term, never the whole line at once. The exact Wilson-sign derivatives are chains of gapped resolvents through marked local stencils, exponentially localized between distinct anchors. In the localized Neumann series \(T=\Delta(1+S_f\Delta)^{-1}\), every term of the remote difference contains both the n derivative and a y insertion, once the term with both y background and its transported color removed is subtracted at fixed tangent. A connecting path uses either an n–y bridge or n–x and x–y bridges; all further bridges and all remaining terms have bounded weighted norm. The factors \(|\Omega|\,|v|\) follow by linearity of the derivative and the exact remote finite difference, while the uniform small analytic chart sums the other insertions. Exponential Wilson bridges obey the displayed algebraic majorant too. These are original AP bounds at literal \(m=O(1/N)\), whose free line bridge is bounded by \(C(1+d)^{-3}\) including the lowest AP shell. The same reasoning with \(u,v\) interchanged treats line 2.

Summing the first term along the one-dimensional line gives \(O(R^{-2})\), from \(\sum_n(1+\sqrt{R^2+\min(n,N-n)^2})^{-3}\); the second gives \(O(R^{-3})\). Multiply by \(1/(N-1)\) and the exact color spectator \(|L_1\times L_2|=O(|u||v|)\), then take fourth moments under the **same original two-link law**, to obtain
\[
 \left|\mathbb E_{\rm true}\big[(X_{\rm completed}-X)_{\rm ker}F\big]\right|
 \le C\frac{\beta^{-2}}{N R^2}.
\]
Since the original selected signed kernel response is \(-2/(3\pi^2M\beta^2R^3)\) to leading order (and at finite mass carries the literal factor \(1-m\) as in 01:12), this is relative \(O(R/N)\) in the whole mesoscopic region. No high-frequency alternation estimate or local perturbation of the actual physical measure is needed.

## Other original weighted terms on this chart

The completion does not differentiate the two selected loop spectators or fixed-reference source rows in its extra directions. Each inactive leak link has only identity touching plaquettes on the two-link chart: the two parallel edges of any adjacent plaquette share their longitudinal coordinate, and the other active line is at transverse distance R. The actual Wilson force and smooth collar derivative of that link vanish at identity (class function, no invariant first jet). The Haar divergence of the added inactive directions is zero pointwise even in the smooth extension: \(P_n^{-1}H=U_n\cdots U_{N-1}\); varying its own link on the left differentiates \(B_n\) by \([T_a,B_n]\), whose a component sums to zero, with \(\Omega\) independent of that link. The active Haar divergence on the pinned chart is the same as the original: the full line H there equals the active plaquette loop in its initial frame, and its derivative with respect to that active link is the same. The added fine Pfaffian score is also controlled: at identity \(\operatorname{Tr}(S_f \partial_{n,a}D_m)=0\) by the single adjoint generator trace. On the chart its difference has two free bridges from n to an active endpoint or an exponentially anchored sign-derivative difference. Thus the exact weighted trace score per unit direction is bounded by
\[
 C\big[|u|(1+d(n,x))^{-6}+|v|(1+d(n,y))^{-6}\big],
\]
with the corresponding exponential errors absorbed by the algebraic terms. This follows from \(S_U-S_f=-S_f T S_f\), tracing between the localized n anchors and then the two active anchors, and from the gapped resolvent chain for the perturbed local derivative. With the displayed leakage coefficients the sum is \(O(|\Omega|(|u|+|v|)/N)\). Multiplying by the actual \(F=O(R^{-3}|\theta|^4)\) gives only \(O(\beta^{-3}/(N R^3))\) in the true chart expectation. No vacuum sign or source normalization is changed.

The above is a comparison of original complete **selected source/force response integrands on the same law**, not a Haar integration by parts in directions transverse to the pinned conditional chart. Such an integration would require its own transverse cutoff derivatives or an unpinned law. Nor does this choose the canonical separated \(s,\tau,c\) sources, or bound the full signed \(Q_\xi\) cubic/contact row or its gauge-law average. No ambient or score claim.
