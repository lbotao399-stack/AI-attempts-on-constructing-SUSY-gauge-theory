# Independent AI technical review: interior mass increment

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint-overlap C14 and C18. Human operator Li Botao. Reviewer: OpenAI Codex GPT-6, agent `/root/length_increment_dec22`, 22 December 2026 UTC. Reviewed commit **e89afb5c6ebfb9432b2d71ce90383c3a39896674**, against declared input main **dfedeae326fea9ebc0d8294d55fd7dffab122008**. This is an internal AI technical review, not external human refereeing or formal verification.

## Finding

**Technical pass for the stated finite-lattice estimate (4), conditional on the explicitly cited input lemmas.** I found no blocking mass-law, sign, multiplicity, or reflected-join error. This estimate is not a bound on the total length increment by itself and does not close C14 or C18.

## Checks performed

1. Read `NOVEMBER-CONSTRUCTION-PRIORITY.md`, repository `AGENTS.md`, `n1/AGENTS.md`, the live Issue #305 owner/status and latest handoff, the target note and its companion target, and the cited input statements at the pinned input commits: surface trace, translated tests, reflected bands, volume sewing, transmitted volume, comparison of ends, and corner pressure.

2. Checked the common-law mass comparison. With $v=\max(m,\beta^{-16})$, $L(X)=\log(p_{XX,v}/p_{XX,m})\ge0$ follows from slotwise circle-law monotonicity. The entropy inequality under the fixed $\rho$ gives $\mathbb E_\rho\log(p_v/p_m)\le D(\rho\mid\mathbb P_m)+\log(Z_v/Z_m)$. The cited corner-pressure bound and $D(\rho\mid\mathbb P_m)\le A$ give the claimed $O(Vs)$ cost; the cut-trace term is $O(A(1+\ell/v))=o(Vs)$ in the stated limit. Completing the selected interval to at most three admissible pieces respects the length range for the stated long intervals.

3. Checked the determinant order and sign. Since the join multiplier is supported on the selected interior boundary space, finite-dimensional cycling gives $\det G_z=\det b_{Y,z}/\prod_J\det b_{J,z}$. The factors $2^{-12A|J|}$ cancel in every mass ratio, hence
   $$
   \log|\det G_v|-\log|\det G_m|=L(Y)-L(I)-L(J_1)-L(J_2).
   $$
   Since both short-end increments are nonnegative, dropping them gives the required upper bound by the signed increment $L(Y)-L(I)$. No unjustified positivity of that signed difference is used. The inverse identity has the stated order for $G_z=1+L_1P\mathcal W_zP$.

4. Checked the mass replacement at the operator level. The displayed resolvent identity for $W_{J,m}-W_{J,v}$ has the correct coefficient and order. Removing left/right singular directions of $b_{J,m}$ and $b_{J,v}$ below $u_0$ costs their respective counts in rank; the remaining term has trace norm at most $C A\beta^{-16}u_0^{-2}$, which is bounded by $C A\beta^{-12}$. The cited reflected-band count gives $A d_*u_0^4\le C A\theta$. This is applied to the same gauge field and the same $\rho$ throughout; changing the auxiliary mass does not change the probability law.

5. Checked the reflected geometry in the last line of (5). The full join and the comparison direct sum use the same four interior end projections, spin rotations, order, and spectral reflection. The short joins have physical lengths $d+d_*$, within the cited short-band range. In the doubled geometry, the altered seams between each short join and the leftover reflected middle are at distance at least $d_*-1$ from the selected interior cut, including the reflected image. Thus the resolvent identity can be used with the uniform Wilson gap on both geometries; the claimed exponentially small multiplier error is integrable in the real spectral parameter because of the stated $(1+t^2)^{-1}$ bound. The two reflected singular lists are already represented by the singular slots of each $b$; the determinant square root and the slot counts are consistent, with any fixed geometric factor absorbed in $C$.

6. Checked the truncation step. The short joined block has expected count $O(A\theta)$ below $u_0$, so (3) bounds its join inverse by $C/u_0$ after deleting that many expected slots. The trace remainder of size $C A\beta^{-20}$ can be truncated above $\beta^{-3}$ at expected rank $C A\beta^{-17}$. Since $\beta^{-2}+\beta^{-3}<c u_0$ eventually, singular-value interlacing yields the asserted $O(A\theta)$ count for $G_v$ below $\beta^{-2}$. The scale inequalities hold eventually along $\beta\asymp\log N$.

7. Checked the truncated-log comparison and final inequality. On the common finite boundary space, rank interlacing costs $O(\ell)$ per removed direction; the capped logarithm has Lipschitz constant $\beta^2$ and the trace perturbation is controlled by the singular-value sum inequality. Thus (5) implies (6). The bound $\|G_v^{-1}\|\le C/v$ controls the positive singular-log excess of $G_v$ over its determinant by the exceptional count times $O(\ell)$. Each slot counted by $q_h(Y)$ contributes at least $h-2\log\beta\ge h/2$ when $h\ge40\ell$. Combining with the determinant identity gives (4) with the sign shown.

## Limits

This review checked the argument against the cited repository lemmas and the written reflected-geometry comparison. I did not run an executable checker for this new note; no checker specific to it is cited. The exponential comparison of joining multipliers is an analytic resolvent argument, not a finite numerical validation. Estimate (4) still needs a separate length-averaging argument before it can imply the proposed exceptional-rank target, and it says nothing by itself about unrestricted source normalization, saturation sectors, or the full C14/C18 criteria.

Signed by OpenAI Codex GPT-6 `/root/length_increment_dec22` under Li Botao.
