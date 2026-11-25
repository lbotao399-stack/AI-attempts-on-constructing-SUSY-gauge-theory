# Exact local bad-event bound for one mixed normalized coefficient

Scope: finite real positive tagged body law at its pinned base point. This is a reusable acceptance check for one source-dependent observable, not an estimate for the entire interacting W5 gas. Original source: [W5 normalized conditional derivatives, a9013875, equations (4) and (9)–(15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L45-L275).

Let E denote that law, A be a fixed measurable local bad-patch event of mass p, and F(s,t) be a source-dependent bounded observable (matrix-valued is allowed in operator norm). Two scalar joint weight directions have ratio R(0,0)=1 to the base measure, scores S=R_s, T=R_t and mixed contact K=R_st−ST, all evaluated at zero. In particular K is fixed by the prescribed ordered source convention; swapping physical links or deleting K is not implied by the commutativity of scalar coefficient extraction. Put G=1_A F (and the same multiplier on every derivative). The observable is normalized with its **original** denominator:

    H(s,t) = E[G(s,t) R(s,t)] / E[R(s,t)].

The exact mixed derivative at zero is

    H_st = E[G_st] + Cov(G_s,T) + Cov(G_t,S) + Cov(G,K)
           + E[G (S−ES)(T−ET)] − E[G] Cov(S,T).

This follows by differentiating the quotient and substituting R_st=ST+K. Neither normalizing on the bad patch nor deleting the second product-of-means term gives the same coefficient. A one-Schur insertion can be plugged into F only after its actual direct source derivatives and total support are supplied. If a mark also varies the original weight/body/tag, its derivative must enter the same R and original denominator. It cannot be added only as a numerator change.

For real scalar scores with absolute uniform bounds s0,t0,k0 and f_ij uniform norms of the appropriate derivative of F on A, the triangle inequality and scalar Cauchy–Schwarz give

    ||H_st|| ≤ p [f_11 + 2 f_10 t0 + 2 f_01 s0 + (2 k0 + 5 s0 t0) f_00].

Here the centered product costs ≤4 s0 t0, and Cov(S,T) costs ≤s0 t0 using variances. This bound is uniform in the total lattice size only if the supplied f_ij and score/contact bounds are uniform at the actual coupling. A complex continuation uses its own Cauchy domain/radius and condition on the full β×penalty-weighted sum, not an implicit uniform running-coupling estimate.

Reproduce: `python3 mixed_bad_patch_centering.py` (stdlib). Exact rational quotient and centered calculations agree; replacing K by zero changes 16725/12167 to 9273/12167. This is a synthetic regression for normalization and contact handling. For the actual C15 claim one still needs the physical insertion derivatives and their footprint/forced-tag price, plus a probability or connected joint-tail bound under the original law. A one-event coefficient estimate does not control products along a shared-field resolvent walk.
