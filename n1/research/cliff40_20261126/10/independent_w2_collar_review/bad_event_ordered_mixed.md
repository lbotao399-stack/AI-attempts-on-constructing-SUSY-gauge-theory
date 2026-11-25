# The normalized mixed response on a fixed local bad event

Scope: conditional-law identity and exact finite algebra fixture, **not** a physical tail or C15 proof. Input is the original [W5 Equations (7), (9)–(11)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L113-L216), with the same fixed real fine bad event as in [the complement calculation](complement_amplitude.md).

Write E for the real tagged expectation at the base coarse field. Put G=1_A F, where A depends only on the unmarked real fine configuration and F is the joint insertion in both source directions. The left-ordered chart has log-noise first derivatives S_a and S_b and mixed derivative K_ab. Equation (7) uses the ordered product B_b B_a on a common bond, not its reverse or a symmetrization. For extra fine marks that affect the body or tags, one must also differentiate those factors; the identity here presumes the incoming body and likelihood remain fixed, as in the stated W5 coarse derivatives. Assume the required complete-norm integrable majorants.

Define R as the original noise ratio between the perturbed and base coarse fields. The observable is E(GR)/E(R), not E(GR), and neither expectation is conditioned on A. At zero, R=1, R_a=S_a, R_b=S_b, and R_ab=K_ab+S_a S_b. Hence with s_a=S_a-E(S_a), s_b=S_b-E(S_b),

    D_ab E_source[1_A F]
      = E[1_A F_ab]
        + Cov(1_A F_a, S_b) + Cov(1_A F_b, S_a)
        + Cov(1_A F, K_ab) + E[(1_A F - E[1_A F]) s_a s_b].

The last two contributions are the one-block and two-block partitions of the complement in Eq. (11). A constant log-score contribution cancels; a configuration-dependent ordered contact generally does not. The identity also applies to an operator-valued F with scalar scores and a Bochner-integrable norm. If A itself moves with the source, these are not the derivative formulas for that moving restriction.

For a fixed A of probability p and uniform bounds B_I on the indicated complete-norm jet F_I, pointwise bounds L_a, L_b, L_ab on scores/contact imply the elementary single-insertion bound

    ||D_ab E_source[1_A F]||
      ≤ p [B_ab + 2 B_a L_b + 2 B_b L_a + 2 B_0 L_ab + 8 B_0 L_a L_b].

Indeed ||G-EG||_1 ≤ 2p B_0 and |s_i|≤2L_i; the first-score covariances can center the score directly. W5 Eq. (8) supplies L_ab ≤ β penalty Σ_b ||A_{a,b}|| ||A_{b,b}||, with every term retaining its physical prediction/tag footprint.

**Unpaid operator bound.** The single-insertion p factor has no separation decay and does not bound products of events in one shared field. For the actual joint source/tag and Pfaffian insertion, bound the absolute connected coefficients after complete physical support, collision, forced-sector, and endpoint labels are restored. The needed input is a uniform rooted joint bad-event tail or connected-cumulant majorant for the single conditional law, carrying the centered score and ordered contact, summed with W5 Eq. (17)'s coverNumber weights and checked against its separate root smallness margin. Uniform bare local inverses and an averaged one-block contraction do not supply that result. No division by the probability of A is allowed.

## Exact negative control

With probabilities (1/6,1/3,1/2), let A select only the first atom. Use local SU(2) trace scores with a=iσ_x, b=iσ_y and prediction mismatch matrices (+iσ_z,−iσ_z,I) across atoms, setting β penalty=1. First traces vanish; the ordered product ba=iσ_z yields K_ab=(-1,1,0). Reversing order negates the contact. Let F on the first atom have jets (2,5,−2,3). Here E(G_ab)=1/2 and Cov(G,K_ab)=−7/18. Exact rational division of jets gives the correct 1/9, 1/2 when the contact is omitted, and 8/9 when the order is reversed. A second fixture with nonzero first scores confirms direct quotient division equals the centered-cumulant formula (−41/36). These are fixtures of the formula, not measurements of the physical conditional ensemble.

Reproduce: `python bad_event_ordered_mixed.py`.
