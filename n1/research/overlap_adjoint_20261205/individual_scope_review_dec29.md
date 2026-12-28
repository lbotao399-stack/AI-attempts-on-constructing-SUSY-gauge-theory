# Independent scientific review of the individual supersymmetry transformations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root/equation_scope, independent same-family internal AI reviewer.
28 December 2026 UTC. Published input **f79c4a622b62b55f03f20207e1eccaf26c5430c6**, tree **2c7838d6eee4db70ba628feffe260888fe9014a9**, including PR 1375.
[Catalog 1.35.0, E12.2](../../milestones/catalog.md#e122) **b007dc5e95d9b7c18fc324723ae16345f685c1ff**.
[Ledger](../../milestones/ledger.json) **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

**Scientific HOLD on E12.2.** Clauses 2 and 4 still require the comparison of the current contact with the separately normalized gauge and gluino variations on each argument of a completed product. This also leaves their individual transformation under the scheme changes of clause 3 to prove. No grade decision or cross-family clearance.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic links, four antiperiodic spin axes, smooth positive-type collar times Wilson weight, fixed orientation, positive exponent, zero angle, trivial imposed center, all saturations and the original signed denominator. Use the same coupling, plateau and zero-energy selections and the hypotheses of the cited estimates, including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) §§7–16, 118–120, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**. Preserve the ordered shared substitutions of Proposition 118.6 and Lemma 118.7, pp. 954–955. First remove the cutoff at fixed selected equal period, then take the local period limit.

## 1. What the current fixes

[Finite (2)–(3)](full_amputated_susy_contacts_dec07.md), [Spin §5](overlap_spin_currents_dec25.md) and [Coefficients (1)–(3)](overlap_local_ward_coefficients_dec28.md) fix the original variation. With current multiplier $Z_N$, slot and connection weights $h_N,t_N$, collar slope $\kappa$ and fitted coefficient $\beta_N$, the bare coupling and the respective coefficients of the clover shift and each endpoint tangent are
$$
 g_0^2=\frac4{\beta_N-2\kappa},\qquad
 \frac{2Z_N}{h_Nt_N},\qquad
 \frac{Z_Ng_0^2}{2h_Nt_N}.
$$
Left deletion of the $s$th odd factor contributes $(-1)^{s-1}$. Moving the odd tangent to the left cancels this slot sign on a link derivative. Every inverse link has the differentiated inverse sign. The weak transpose includes the draw law.

[Contacts (1)–(2)](overlap_full_action_contacts_dec26.md) **8bfeb1bac0f827d795692e19a75b7237e6197959** and [Ward (1)–(5)](overlap_full_action_ward_dec26.md) determine the polynomial action, including numbers. For incident labels $J$ of tops $\Delta_i$, the current on the profile derivative has contact weight
$$
 W_J=\frac92+\sum_{\substack{i\in J\\\mathrm{incident\ labels}}}(\Delta_i-4).
$$
A normal jet of multi-index $\beta$ has field top at most $W_J-|\beta|$. The separated matrix in Contacts §2 detects the centered field after the proper subsets are removed. The vacuum then detects the number. [PhysicalLine (5)](overlap_physical_current_line_dec26.md) and [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md) fix the phase and scale. [Conserved §8](overlap_conserved_currents_dec26.md) and [Coincident Theorem 5](overlap_coinciding_ward_dec25.md) exclude a polynomial odd improvement of top $5/2$. A curl pairs an antisymmetric tensor with a symmetric Hessian. Current contacts tested on the derivative vanish inside a constant plateau. An independent addition to the divergence tested on the plateau need not vanish.

## 2. A change invisible to the completed identity

[Measured (1)–(6)](overlap_gap_ward_measured_dec27.md) and [Ordered §4](overlap_gap_ward_ordered_dec27.md) act on the completed word. [Products §1](overlap_equation_products_dec28.md) **c4b120b2973f67b1abafc546cf7f96de0f134bde** distinguishes equation insertions from derivatives on a selected measurement.

For the two pure rows $Z_N\mathcal E_1,Z_N\mathcal E_2$, suppress the common measured factor and write the current product as $T(J(\partial f),I)$ on the profile $f$ beside the physical list $I$. [WardLimits (11)](overlap_local_ward_limits_dec28.md) and [Calibration (10)–(12)](overlap_completed_calibration_dec28.md) **c6cecfe8646bb7ec0c93585b7b1e3e3b778b9154** give, respectively,
$$
 (-T(J(\partial f),I),0),\qquad (0,T(J(\partial f),I)).
$$
At the cutoff the changes are $\Delta,\Delta/q_N$ with $q_N$ the relative gauge coefficient. Thus the change of $q_NZ_N\mathcal E_2-Z_N\mathcal E_1$ is $q_N(\Delta/q_N)-\Delta=0$. In the original difference the change $(1-q_N^{-1})\Delta$ cancels against the six breaking changes exactly. The readings $m_A,m_B$ of [Rank (5)–(7)](overlap_gluino_rank_dec27.md) distinguish its null direction $U_*$ and current direction $V_J$ by $m_B(U_*)=0$ and $m_A(U_*)m_B(V_J)\ne0$. This distinguishes the two insertion products. A current contact can move between the two prescriptions. The common identity alone cannot select its assignment.

## 3. First missing comparison

Take the even clover $i$ and ordinary six-run gluino $j$ of [Curvature (1), (9)–(12), §7](overlap_completed_curvature_dec28.md) **7d10592356da699c89551b909406a988027e417d**. At equal site $v$ the two deletion kernels add to $(1-D)+D=1$ for the half-overlap $D$. With spacing $a$ and bare coupling $g$ the shift carries $+2g\sqrt a Z_N/(h_Nt_N)$ in source order and its negative in field order. The limiting spin matrix after division by the positive coefficient has rank two on a positive product integral. Curvature (12) gives unmasked growth in the units $\beta_N(U_*)$ of Calibration (1), with the masked coefficient exactly zero. The completed comparison keeps the actual complementary products in this subtraction.

At equal paths let $R_v$ be the shared adjoint transporter and $X$ the link derivative of Finite (3). In the invariant metric
$$
 (X R_v)^T R_v+R_v^T(X R_v)=X(R_v^T R_v)=0 .
$$
For curvature $F_p(v)$ in plane $p$ and gluino $\lambda(v)$, the variation on $i$ contains $(X R_v)F_p(v)+R_v(X F_p(v))$. The variation on $j$ contains $(X R_v)\lambda(v)$. Their transport contributions cancel in the contraction. This gives no separate comparison of the two renormalized responses. Unequal paths require both actual products. Even on the polynomial side, [Clover gauge (1)–(3)](overlap_curvature_gauge_dec27.md) detects a nonzero gauge action on a fixed clover test with separated exterior, whereas a coincident top-four label has $W_J=9/2$ at $\beta=0$. [Gauge (5)](overlap_marginal_gauge_dec27.md) excludes this jet. A secondary gauge row is allowed there.

## 4. A sufficient test

Mark the varied argument before the shared substitutions. Keep each original velocity separately in [Field equations (16)–(18a)](overlap_schedule_field_equations_dec26.md), varying earlier counterterms too. With even source product $T$, measurement pullback $u_Y$, charge matrix $C$ and skew matrix $B=\dot D C^{-1}$ of [Incidence (1)–(2)](overlap_variation_incidence_dec27.md), the left deletions $\partial_l,\partial_m$ give the following term inside the overall gauge minus
$$
 B^{lm}(\partial_l T)(\partial_m u_Y)
 +\tfrac12 B^{lm}T\partial_l\partial_m u_Y.
$$
Keep both differentiated positions in the first term. Prove separate bounds with the actual complementary products, beginning with the two transport responses above. For polynomial blocks containing the marked position subtract the completed proper blocks and test Contacts §2 on relative coordinates $u$ with $g(x)u^\beta\chi(u)/\beta!$ for compact smooth $g,\chi$ and $\chi=1$ near zero. The same matrix and vacuum then determine each row if the marked estimates and spectator independence hold. Verify equality on every sublist, extend through the measured graph and summable tails, and check conjugation by the local source substitution and scalar factor of [Null (12)](overlap_schedule_null_operators_dec26.md) on each individual row with the same plateau normalization. This calls for control of renormalized marked products. Separate convergence of every bare summand is unnecessary.

Signed by OpenAI Codex GPT-6 /root/equation_scope under Li Botao.
