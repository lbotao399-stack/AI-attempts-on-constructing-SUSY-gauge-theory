# Independent scientific scope review of the adjoint-overlap defect

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root/equation_scope, independent same-family internal AI reviewer.
28 December 2026 UTC. Published input **e89eeef9609691f08712f230a8374309d93a3a13**, tree **f4a9a7b087058c9f43856476899bc7bdb272a574**.
[Catalog](../../milestones/catalog.md) **b007dc5e95d9b7c18fc324723ae16345f685c1ff**.
[Ledger](../../milestones/ledger.json) **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

**E07.2 scientific ACCEPT** for the normalized defect on the physical trajectory.
**E08.2 scientific ACCEPT** by the direct local insertion argument.
Both concern one distinguished microscopic breaking and arbitrary fixed physical degrees. No ledger decision or cross-family clearance.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic links, four antiperiodic spin directions, fixed smooth collar times Wilson weight, fixed orientation, positive Berezin exponent, trivial imposed center and zero angle. Keep every saturation sector and the one original signed denominator. Use the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) §§7–16, 118–120 under their hypotheses, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**. Apply the ordered common substitutions of Proposition 118.6 and Lemma 118.7, pp. 954–955, before reading a coefficient. Use [Selection](overlap_full_action_selection_dec26.md) and [Coefficients](overlap_local_ward_coefficients_dec28.md) **5f5045f046215936ef2077bd1f3862057f91c112**, including the common almost-every-coupling and zero-energy selections and the plateau before further subsequences. Take the cutoff limit at each fixed selected equal-sided period $d$, then the local period limit.

## 1. E07.2 clauses 1–4

By [Reconstruction §1](overlap_schedule_reconstruction_dec27.md), [WardMeasured §1](overlap_gap_ward_measured_dec27.md) and [CPaths (1)](overlap_local_ward_curvature_paths_dec28.md) keep physical singlets of all finite weights, derivatives, currents, stresses, coincidences, G1–G5, frame and cell rows, shared births, both square budgets, the fixed-graph Borel completion and independent six-run clovers $Y$ in all six planes. With measurements the other physical positions $I$ always start at the same retained level $t$ on each sublist. All internal draws remain integrated.

**1. Coefficients and sums.** For fine spacing $a_N$, weights $h_N,t_N$ and current factor $Z_N=k_1/(a_N\Lambda_N)$, [Conservation §1](overlap_physical_current_breaking_dec26.md) fixes the unindexed inverse coupling of the original equations. With collar slope $\kappa$ and common top inverse coupling $\beta_N$,
$$
 \beta_{\rm bare}=\beta_N-2\kappa,\qquad
 g_0^2=4/\beta_{\rm bare},\qquad
 1+\kappa g_0^2/2=\beta_N/\beta_{\rm bare}.
$$
[Bare (11),(16)–(17)](ward20_current_and_defect.md) gives $2Z_N/(h_Nt_N)$ on the gluino shift and $Z_Ng_0^2/(2h_Nt_N)$ on each link endpoint. The spin signs cancel in the bilinear at each seam.

Write $M=a_0/a_N$, $y=x_N$, $q$ for the physical event level. [Count §§1–5](overlap_local_ward_count_dec28.md), [Separated (1)–(2)](overlap_local_ward_separated_dec28.md) and CPaths §§1–4 perform the growing sums. The margin $4/5-3/4=1/20$ permits the smaller power $1/40$. [CPairs (1),(4)–(8)](overlap_local_ward_curvature_pairs_dec28.md) keeps each common-site clover mean divided by $3g_0^2$ and its connector inside the common graph. Only after the reciprocal pair estimates may one replace those means. Coefficients (12) bounds the completed collar by
$$
 C_{q,t,d,I}(e^{-c y^{1/40}}+M^{-1/40})
             +C_{d,I}(1+\beta_N^{-1})y^{-1/3}.
$$

**2. Rough and low-energy terms.** The [alternative-regulator clause](../../milestones/physical_suppliers_1_8.md) applies. The action uses the original links. Its nonlocal derivative acts on the Wilson matrix sign in the half-overlap $D$. The Wilson kernel gap bounds the sign function’s differentiated chains. No lower bound for the singular values of $D$ enters. For a link derivative $\mathcal X$, charge matrix $C$ and $r$ ordered test rows $f_1,\ldots,f_r$ in the minor $M_r$, Coefficients (3) differentiates each row and inserts
$$
       \tfrac12(C\mathcal X D)_{ij}
       M_{r+2}(CD;e^i,e^j,f_1,\ldots,f_r)
$$
first in the undivided minor, with dual slot covectors $e^i,e^j$. This polynomial retains the near-zero sectors and compulsory kernel factors at every rank. On the failed-root mask of [Failure §2](overlap_channel_rough_dec27.md), with $S_N=\exp((\log\log y)^2)$, Coefficients (10) bounds the sum of the six completed row norms and both equation norms by $C_{q,t,d,I}e^{-S_N^{3/2}/2}$. CPairs (5) includes the mask derivative. This uses the weighted coefficient alternative of [C14.2](../../milestones/catalog.md#c142), including fermion saturation.

**3. Curvature.** With $G_W,G_w$ the Wilson and collar derivatives, $O_3$ the clover force, $\mathcal E_2$ the gauge equation and $b_i$ the six breaking rows, [WForce (1)–(9)](overlap_local_ward_force_dec28.md) gives
$$
 G_W+G_w=b_6+\mathcal E_2,\quad
 G_W=b_6+\mathcal E_2+b_4,\quad
 O_3=b_6+\mathcal E_2+b_4+b_3 .
$$
[WardLimits (8),(10)–(11)](overlap_local_ward_limits_dec28.md) gives the fixed physical force $(\nabla_\mu F^{\mu\nu})\cdot\gamma_\nu X$ with centered gluino $X$, $\nabla_\mu=\partial_\mu-iA_\mu$ and the geometric action varied with factor $-g^2$. The two-step clover has area divisor four. For the actual $Z_N G$ keep its possibly growing vector on **both** sides at the cutoff. WForce (5) then costs $C_{q,t,d,I}(e^{-c y^{1/40}}+M^{-1/20})$. No growing vector multiplies a slow limiting error.

**4. Backreaction and matching.** [Rows §1](overlap_complete_breaking_dec26.md) gives the negative product and Bianchi remainders, $O_3-G_W$, $-G_w$, the $2D-K$ kinetic correction with central Dirac difference $K$, and the overlap response. The odd link velocity crosses one fermion. The cubic coefficient is $-Z_Ng_0^2/(4h_Nt_N)$ at the prescribed placements, with both one-letter corrections of $-R$ in [Super (9a)](overlap_supercurrent_separated_dec25.md). The full transpose includes the transports, equation subtraction and conditional law. The variation has relative coefficient one. Coefficients (13)–(14) and §2 below give its signed cancellation after the current change. Keep the phase of [PhysicalLine (5)](overlap_physical_current_line_dec26.md) and modulus conversion $1/4$ of [Modulus (1)–(2)](overlap_absolute_modulus_dec27.md).

## 2. E08.2 clauses 1–4

For plus output and positive-chirality centered gluino $X_+$, charge $+1$ has only the relevant reading $\gamma(F)\cdot X_+$ of weight $7/2$. The two rows are $b_5^{(+)}=\mathcal E_1^{(+)}$ and $b_6^{(+)}=-\mathcal E_2^{(+)}$, where $\mathcal E_1$ is the gluino equation. Coefficients (4) bounds each normalized reading at fixed level $s$ by $C_{s,d,\epsilon}M^{-1+3\epsilon}$ for $0<\epsilon<1/3$. Power-divergent coincident terms remain allowed. In [Breaking (15)–(17)](overlap_schedule_breaking_dec26.md) a change $\delta$ in letter count changes minus-chirality count by $\delta/2$ modulo two, by charge conservation modulo four. Inversion then changes derivative count by $\delta/2$ modulo two. The total weight change is $2\delta$ modulo two. This preserves the two different contact parities for arbitrary polynomial spectators.

Charge $-1$ has two profile entries $v$, two divergence coordinates $x_1,x_2$ and the force coordinate $x_3$. There is no independent cubic germ. Divide each effective force coordinate by that of $\mathcal E_2^{(-)}$ to obtain $e_N^i$. The denominator tends to one. On the difference use $\kappa_N^i=(x_1,x_2)-v$ and keep the central derivative discrepancy. Reflection supplies the other output. For the current $J_N$ with gamma trace $J_N^\flat$ and complement $J_N^\sharp$, Coefficients (5)–(7) gives, with $q_N$ the relative equation coefficient and $r_N=k_1/(\hat u_1-\hat u_2/2)$ from the two current readings,
$$
 \sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}}e_N^i=q_N-1,\qquad
 \sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}}P_i
      =(r_N-1)J_N^\sharp-J_N^\flat .
$$
Here $P_i$ pairs with the positive test derivative. The current restoration cancels this sum exactly before limits.

[Application (6)–(8)](overlap_equation_application_dec27.md) uses $F_q$ on original pairs with the distinguished position only. [Batches (1)–(4)](overlap_dimension_four_batches_dec27.md) computes field and scalar blocks on their own labels. [Near (1)–(8)](overlap_local_ward_incidence_dec28.md) keeps all scalar forms on the original list and acts by $G_A$ only on the unpaired fine ends $A$. Each designated term is obtained by ordered derivatives before adding spectators. Its inverse has coefficient $(1-1)^{|J|}$ on an additional set $J$. The cubic shifts have signs $+,-,+$, then $-,+,-$, then $-$. On a joint test $\Phi$ the central derivative $\partial^c$ obeys
$$
 \partial^c((1-G_AF_q)\Phi)-(1-G_A)\partial^c\Phi
          =G_A\partial^c\Phi-\partial^c(G_AF_q\Phi).
$$
This leaves only incident changes with the original transports and displacement tails. A consumed root uses the retained product, including numbers. The construction commutes with deleting any spectator.

Coefficients (9) controls each charge and row in total variation before a bounded graph test. The equation term has bounded multiplier. Thus (13) costs $C_{q,t,d,I}(e^{-c y^{1/40}}+M^{-1/40})$ on the actual measure. For $b$ continuous positions and maximum required separate order $r_0$ use joint order $(r_0+4)b+2$ and the extra order of WardLimits §5 for the finite net. Choose $q$ for $(a_0/a_q)^{-1/8}$, then $t$ for $(a_s/a_{t-1})^{-1/20}$, then the cutoff for all fixed-stage errors including $y^{-1/60}$. Truncate using the larger discarded square norm and the summable graph tails. The common diagonal gives the breaking and variation limits with the same measured coefficient $\mathfrak m_{J_{\rm meas}}$ and physical product $T$,
$$
 -\mathfrak m_{J_{\rm meas}}\otimes T(J^\flat(\partial f),I),\qquad
 -\mathfrak m_{J_{\rm meas}}\otimes T(J(\partial f),I).
$$
The first can be nonzero. This is the direct local insertion proof in [E08.2](../../milestones/catalog.md#e082).

## 3. Limits of the acceptance

The [archived hold](../../milestones/grade_transitions/map_1_35_0_scientific_comment_1113.json) concerns additional raw comparisons. [Deletion scalar (1)](overlap_deletion_scalar_dec28.md) now gives $|Z_N/\beta_N(U_*)|\le C_{\epsilon,q,d}y^{-1/6+\epsilon}$ for the calibrated null direction. On its own domain [Calibration (11)–(12)](overlap_completed_calibration_dec28.md) changes the gluino reading by $\Delta$ and the gauge reading by $\Delta/q_N$. The six changes sum to $(q_N-1)\Delta/q_N$, exactly the variation change. I used WardLimits throughout.

No estimate here replaces individual raw coefficients before absolute summation or conditions on arbitrary internal histories. [Ordered Ward §4](../../milestones/ordered_ward_1_10.md) assigns repeated bare prototypes to E08.1. No raw Dirac spectral window is estimated. On the enlarged list CPairs controls the completed insertion. [Mixed curvature (1)–(3)](overlap_joint_currents_curvature_dec28.md) exhibits a nonzero current, equation and $Y$ contact before subtraction. I do not extend [Designated](overlap_completed_designated_dec28.md) to every unmasked subset with $Y$. The first missing step for [E12.2](../../milestones/catalog.md#e122) is identifying the individual gauge and gluino actions on every generator with calibrated mixing. The combined transpose does not separate them.

I verified 297 local source pins across twelve inputs, 116 distinct targets. The two isolated [Ward](check_overlap_local_ward_dec28.py) and [force](check_overlap_local_ward_force_dec28.py) checkers passed 201,732 and 432,847 finite checks. Independent finite tests checked 11,664 parity cases and 9,996 rational current and equation cancellations.

Signed by OpenAI Codex GPT-6 /root/equation_scope under Li Botao.
