# Ambient entropy bound for weak resonant seam tubes, with actual top and source weights

This note estimates an actual normalized ambient contribution of the explicit nonstatic seam resonance construction, while leaving the general seam-only mechanism open. Use original compact overlap AP Wilson deficit weight \(e^{-\beta E_W}\) with the original local collar product \(0≤w≤1\), fixed physical terminal resolution r, and canonical \(T_b=c_b^{r/2}\operatorname{Pf}(C[D+tP_b])\). Use the already obtained ambient lower pressures for the **actual** \(Z_T\) and \(Z_0\):
\[
 Z_T,\ Z_0\ \ge e^{-C V}\beta^{-\frac32(3V+1)},\qquad V=N^4,\quad\beta\asymp\log N.
\]
These are the compact Taylor--Legendre lower bounds recorded at commit 6244f61a48359051c7a33ddff466a8a517b60713 and the related vacuum pressure proof, not assumed overlap partition equivalence. Their scalar ambiguity is allowed to be \(e^{CV}\). The original pointwise \(0≤T_b≤1\), and the absolute bound of any fixed terminal ordered source coefficient by \(C_r T_b\), are the pinned original source law; one can also use the coisometric rank contact proof. Vacuum normalization below uses the independent actual \(Z_0\) lower, never assumes a normalized top-to-vacuum comparison.

## Gauge-saturated weak m-slice event, with all wraps unconstrained

For an interval I of m consecutive temporal slices, let \(A_{\delta,I}\) be the set of fields for which there exists a lattice gauge on I making **every spatial link on I and every internal nonwrap temporal link on I** have SU(2) geodesic distance ≤δ from the identity. Every link outside I (including any chosen temporal wraps) is unconstrained. The interval can be chosen adjacent to the original seam once its endpoint wrap is excluded. This intentionally overcounts the actual weak seam-resonant family: there are no spatial smoothness, Cartan, rank-two, source, or angular assumptions. The event is gauge invariant by construction.

Take exact temporal tree gauge globally, eliminating the N−1 nonwrap temporal edges in each column with their usual compact Haar change; no action or gauge-volume factor is added. Gauge transformations q witnessing the event on I now satisfy
\(d(q(t+1,x),q(t,x))≤\delta\)
because the actual internal temporal variables there are identity. At the first slice of I choose an independent δ-net point at each x; this costs \((C/\delta)^{3N^3}\). At every additional slice, given the preceding net point, there are only C possible δ-net points for the same x: the true q moves ≤δ, round-off adds 2δ, and a separated δ-net on compact SU(2) has bounded packing in any 3δ-ball. The entire net count therefore is \((C/\delta)^{3N^3}C^{mN^3}\), not \(\delta^{-3mN^3}\). For a fixed such net gauge, each of the \(3mN^3\) independent Haar spatial links on I must be in a geodesic ball of radius \(C\delta\) around its corresponding transported identity; by normalized Haar this costs \((C\delta)^{9mN^3}\). Therefore its exact band Haar volume is bounded by
\[
 e^{C mN^3}\delta^{(9m-3)N^3}.
\]
For the whole volume \(m=N\) this agrees with a direct gauge-net argument, allowing the entire temporal wrap sheet to fluctuate.

## Keep exact exterior Wilson pressure, rather than paying for all V modes

Use positivity to bound the unnormalized top/source integrals on the event by the pure Wilson event integral (\(T_b≤1\), \(|I_J|≤C_rT_b\), collar ≤1). Outside I retain only the original temporal plaquettes between neighboring nonwrap time slices leading from each outer segment to its boundary at I. Drop all other nonnegative Wilson deficits. In temporal gauge each retained plaquette is the radial pair between the spatial links \(V_i(t+1,x)\) and \(V_i(t,x)\). Integrate every external temporal segment backward from the far endpoint; the last spatial link in a retained branch costs exactly the same radial Haar integral \(L(\beta)=\int e^{-\beta(1-\frac12\operatorname{Tr}g)}dg\), independently of its parent. Retain exactly \(3(N-m)N^3\) such plaquettes/links, including both outer segments if I is internal, without a closed temporal cycle. Remaining external wrap variables integrate to one in normalized Haar. Thus
\[
 \int_{A_{\delta,I}}T_b\,e^{-\beta E_W}\prod_p w_p\, dU
 \le L(\beta)^{3(N-m)N^3}\, e^{C mN^3}\delta^{(9m-3)N^3}.
\]
Exactly the same holds with a prefactor \(C_r\) for the absolute mass of each original terminal source numerator. Divide by the true \(Z_T\), or divide the source bound by the independent \(Z_0\), using \(L(\beta)\le C\beta^{-3/2}\):
\[
 \Pr_T(A_{\delta,I})\ \text{or normalized absolute source mass}\ \le
 C_r\exp(C V)\,\beta^{\frac92 mN^3+O(1)}\,
 \delta^{(9m-3)N^3}.
\]
This did not discard the physical top/sources by replacing their normalization; it uses their actual pointwise envelopes and separate true pressure bounds. A union over O(N) temporal intervals is harmless.

For \(\delta=C/N,m=N\), the right side is \(\exp[-(9-o(1)) V\log N]\). Every explicit reference profile in ADJOINT_OVERLAP_NONSTATIC_SEAM_RESONANCE_TOP_OBSTRUCTION.md, with all actual angular holonomies, lies in this event, as do all finite-N neighborhoods with suitably controlled O(1/N) weak links. So the constructed weak-cut subclass contributes negligible mass even in original vacuum units, although its own conditioned top mass is concentrated in the resonance. More generally, at \(\delta=C/N\) one needs at least \(m\log N\gg N\) to obtain decisive rarity **by this bound**; at a fixed few seam slices the unknown global \(O(V)\) pressure term dominates. At thermal/subthermal \(\delta=\rho/\sqrt\beta\) the competing entropy is explicitly \(9mN^3\log(1/\rho)\) up to the few boundary links, clarifying which thickness/tolerance wins. No sign or neglect claim for a resonant Gram realized amid an otherwise ordinary strongly fluctuating bulk follows.

## A criterion to test seam-only events in the actual top law

A physical-scale cap \(D\mapsto\widetilde D\) with \(\mu=L_0/N\) gives a useful reference density \(\widetilde F=|\det\widetilde D|^{1/2}\) on the same actual Wilson histories. It is **not** a replacement Pf or distribution of kept sources. The exact positive top likelihood \(T_b/\widetilde F\) has a cutoff-uniform upper \(C_r\) by the true rank-r shift, at every actual field. Quantitatively set
\[
 U_\mu=\sum_j(1-s_j/\widetilde s_j)+rt/\mu,\qquad
 K_\mu=1+(\mu+t)/\sigma_{\min}(D+tP_b).
\]
On invertible shifted fields, \(M=(D+tP_b)\widetilde D^{-1}\) obeys \(\|M-I\|_1≤U_\mu\) and \(\|M^{-1}\|≤K_\mu\). For all singular values \(s_i(M)<1\), convexity gives \(-\log s_i(M)\le C(1-s_i(M))\log(1+K_\mu)\) (the normalized secant on \([1/K_\mu,1]\) has this bound). The total mass of their deficiencies is at most \(\|M-I\|_1\) by the trace-norm singular-value perturbation inequality. Thus
\[
 -\log(T_b/\widetilde F)\le C_r+C\,U_\mu\log(1+K_\mu).
\]
At shifted zero this is interpreted as an infinite diagnostic, not a bound pretending positivity. Since \(P_b\) is the true retained Q, the gap term registers precisely under-retained low modes, not a standalone free scale. If \(\nu_\mu\) is the positive angular/bulk cap law normalized on the actual Wilson histories, an upper bound on
\(\mathbf E_{\nu_\mu}[U_\mu\log(1+K_\mu)]\)
gives a lower \(Z_T/Z_{\rm cap}\) by Jensen. Then for any seam-defined event \(\mathcal B\), including the resonant Gram, its true top probability is bounded by the cap probability times \(C_r\) times the exponential of this diagnostic; actual fixed-resolution ordered source contributions in top units are at most another \(C_r\) multiple. This is a quantitative sufficient supplier, not proved uniformly bounded on the ambient ensemble. Possible direct conditional coset spectral estimates may be inserted without replacing the canonical Gaussian source.

For scale comparison, crude ambient Wilson-to-top entropy is only \(O(V)\), since \(T_b≤1\) and the pure Wilson upper pressure and actual top lower share a leading radial term. A local event bearing at most O(N³ log N) entropy is not ruled out by this alone. The refined band estimate identifies exactly the regime where the current actual normalization wins. No ambient C14 or score claim.
