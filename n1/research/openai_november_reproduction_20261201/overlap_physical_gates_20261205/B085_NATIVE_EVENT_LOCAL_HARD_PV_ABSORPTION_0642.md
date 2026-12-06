# Event-local hard-PV absorption without a global density comparison

Fix an original exterior. Let \(p\) be the genuine product reference after absorbing the one-link hard PV restrictions. Write the remaining literal signed weight \(w=hv\), with \(h>0\) the residual hard factor and \(v\) carrying the full soft, shell, anchor and source/contact factors, including signs and zeros. For a selected link in column \(c\), assume the conditional oscillation of \(\log h\) is at most \(\eta_c\) uniformly on the genuine coordinate product. No total oscillation of \(h\) is assumed. Define \(H=\int h|v|\,dp\) and \(\|f\|_h=\int h|f|\,dp\).

In column \(c\), \(T_c\) refreshes a uniformly chosen set of exactly \(K_c\) out of \(n_c\) links by their independent references, \(R_c=I-T_c\), and \(Q_i=I-P_i\) where \(P_i=\mathbb E_i\). For nonempty \(J\) put \(D_J=\sum_{c\in J}K_c\eta_c\), \(R_J=\prod_{c\in J}R_c\), and
\[
 L_J=\Big(\prod_{c\in J}\frac{K_c}{n_c}\Big)
     \sum_{(i_c)_{c\in J}}\left\|\prod_{c\in J}Q_{i_c}v\right\|_h.
\]
Then
\[
 \|R_J(hv)\|_1\le e^{D_J}L_J+
       (2^{|J|}-1)(e^{D_J}-1)H. \tag{1}
\]

**Commutator.** Expand \(R_J\) over \(S\subseteq J\). For nonempty \(S\), couple the old draw \(x\) to the refreshed draw \(y\). They differ at no more than the selected links, and both have marginal \(p\). Thus \(|h(y)-h(x)|\le(e^{D_J}-1)h(y)\), giving \(\|T_S(hv)-hT_Sv\|_1\le(e^{D_J}-1)H\). The empty term commutes exactly.

**Weighted telescope.** For fixed selected set \(A\), \(I-\prod_{i\in A}P_i=\sum_{i\in A}(\prod_{\ell\in A,\,\ell<i}P_\ell)Q_i\), in any fixed order. Across disjoint columns all operators commute. Every product \(P_B\) left of the mixed differences replaces at most \(K_c\) links in column \(c\). Positivity and self-adjointness with respect to \(p\) yield \(\|P_B f\|_h\le\int P_B h\,|f|\,dp\le e^{D_J}\|f\|_h\). Average the selected sets independently across columns. Each designated site occurs with probability \(K_c/n_c\). This establishes (1), without square roots or a ratio involving the signed weight.

**Event bound.** If the literal four-column event \(A\) satisfies \(\|T_S1_A\|_\infty\le(Cd)^{|S|}\) for every \(S\), expand \(I=\prod_c(T_c+R_c)\) and transfer the \(T_c\)'s onto the indicator using self-adjointness:
\[
 \left|\int_A w\,dp\right|\le (Cd)^4 H+
 \sum_{\varnothing\ne J\subseteq[4]}(Cd)^{4-|J|}
 \left[e^{D_J}L_J+(2^{|J|}-1)(e^{D_J}-1)H\right].
\]
The conditional bound holds for a product of four single-column resonance indicators with uniformly bounded one-column refreshed Haar density. If the native event is not a product, supply that partial smoothing estimate or a product cover. Exterior-bad sets must be controlled against the original variation, not discarded or measured under the reference. For an absolute-variation event bound, apply the theorem to \(|v|\) with its own mixed norms; arbitrary signed mixed bounds do not transfer to \(|v|\).

At \(d\asymp\beta^{-1/2}\), \(I_*\asymp\beta\) and \(K_c\asymp\beta\log\beta\), the hard term is \(O(d^4 H)\) if \(\eta_c=O(d^4/\max_c K_c)\), i.e. \(O(\beta^{-3}/\log\beta)\). The genuine hard-locality estimate on a common thinned cap can reach this decay under its stated locality and geometry hypotheses. No factor of the entire column size enters. The remaining requirements are the literal hard-weighted energies \(L_J/H=O(d^{|J|})\) and original exterior coverage. This is an upper bound on the signed event integral, not a sign or a mass-tuning certificate.

The exact nonuniform product fixtures check 540 weighted telescoping, commutator and combined inequalities. They validate the algebra only; the physical exterior and contact bounds are not supplied by the fixtures.

The thinning estimate alone does not verify Fisher control after absorbing the one-link hard restrictions. Use the actual post-absorption Fisher bound to choose K_c, then recheck K_c ≤ n_c and K_c η_c = O(d⁴). A Fisher bound for the untilted caps is not sufficient.


**A conservative post-absorption Fisher scale on verified smaller caps.** With the hard trace logarithm \(F(x)=\log(x+\tau^2)-\sum_{a=1}^{k-1}(\tau^2/(x+\tau^2))^a/a\), scalar differentiation gives \(F'(x)=(1-(\tau^2/(x+\tau^2))^k)/x\), extended continuously at zero. Using \(1-(1+z)^{-k}\le\min(1,kz)\),
\[
 \|M F'(M^\dagger M)\|
 \le \sup_{\sigma>0}\min(\sigma^{-1},k\sigma/\tau^2)
 \le \sqrt{k}/\tau.
\]
The trace variation is \(\partial(\tfrac14\operatorname{Tr}F)=\tfrac12\operatorname{Re}\operatorname{Tr}(F'(M^\dagger M)M^\dagger\partial M)\). The same native pin trace bound on \(\partial M\) therefore gives a one-link logarithmic derivative \(A\le C\sqrt{k}/\tau\). On a coordinate cap of geodesic diameter \(O(\tau/\sqrt{k})\), the one-link tilt has bounded oscillation. For an actual reference \(p_0\) there with \(I(p_0)=O(k/\tau^2)\), let \(p_h\propto p_0 e^{L_h}\) with all other links fixed at the cap anchor. Then \(p_h/p_0\) is bounded, and \(|\nabla\log p_h|^2\le 2|\nabla\log p_0|^2+2A^2\) gives \(I(p_h)=O(k/\tau^2)\). Thus at \(\tau\asymp\beta^{-1}\), \(k=O(\log\beta)\), a safe fixed refresh count is \(O(\beta^2\log^2\beta)\), provided enough genuine links with these reference properties are present. The hard bound must then use the larger \(K_c\). This supplies a conditional trade-off; it does not transfer an exterior concentration estimate from the larger thermal caps to these smaller caps.

The same replay checks the rational scalar-kernel identity and scaling inequalities on 3,600 rational inputs (10,800 exact checks), separately from the 540 refresh inequalities.
