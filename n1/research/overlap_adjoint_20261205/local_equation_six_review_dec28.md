# Scope review of the six-component local equation response

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Six (1)–(4), including the optional zero for a pure clover current](overlap_local_equation_six_dec28.md), blob **6935fe8d0bd0b785795ed6de11901e2427cea8b2**, at **8a0d1bb584dfd5fe491bd170d4eb36aaa097b1f6**, tree **a7e61b9d6002ea45f9d4983ee7f743fe0014059f**. All 18 local references agree at this revision and input **9e9100967170b774d7e75e95f0bd36f1b91caf20**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic gauge links, four antiperiodic spin axes, fixed smooth collar and orientation, zero angle and trivial imposed center, positive exponent, all saturations and one original signed vacuum division. Assume the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120, including Proposition 118.6 and Lemma 118.7. Keep both selections and the cutoff limit at fixed sufficiently large retained level $t$ and fixed selected period $d$ before the period limit.

## 1. The lift and subtraction

At weight three the only position order is zero. The invariant color pairing of the irreducible adjoint is symmetric and unique up to scale. The alternating spin pairs therefore have dimension $\binom42=6$. For the charge matrix $C$, chirality $\gamma_5$ and projections $P_\pm$ of [Running (1)](overlap_running_witness_dec25.md) the matrices are $CP_\pm,C\gamma_\mu\gamma_5$ with $\mu$ running over the four axes. The half in [Bilinear (1)](overlap_bilinear_measured_contact_dec27.md) counts each increasing pair once. With slot weight $h_N$ the unweighted coefficient of the diagonal lift $\mathcal D_N[\mathsf w]$ in the ordered stencil basis is $h_N^{-2}\mathsf w$ by [Mass §1](overlap_ward_mass_retained_dec28.md). No physical matching factor is introduced.

[Words (3)](overlap_occupied_words_dec24.md) gives $\mathrm i^2=-1$ for passage from the two centered operators to field order. Keep the relative cubic sign of [Tests §1](overlap_ward_physical_tests_dec28.md), the three single signs $+,-,+$ of [Equation §2](overlap_local_equation_rows_dec28.md) and the original exterior permutations. Both lifted profile transitions change sign across a seam, so their diagonal product is even.

The two masses have charge two modulo four. For each axial component a proper pair flip containing its axis reverses that component. Thus [Matching §1](overlap_current_comparison_matching_dec26.md) gives zero unmarked vacuum value at every site already for the raw on-site basis. This symmetry argument concerns the unmarked law. A chosen frame in [Moments §2](overlap_spectrum_moments_dec25.md) need only translate with its site. Its reading can retain all four axial components.

## 2. The first integration and the extra inverse power

Let $a=a_N$, $M=a_0/a$ and write $a\mathcal R$ for the hit before its number. With $f$ the physical test, including an assigned derivative, and $b$ the equation test, retain $f(ao)b(av)$ at the physical root $o$ and the actual slot $v$. Keep both arguments in the cover even if the slot has no surviving letter. The differentiated chain has the two fixed-end sums of [Startup §3](overlap_breaking_multiple_start_dec28.md). Failed faces keep their force with the common collar. In each copy [Local §2](overlap_joint_schedule_local_dec26.md) holds the union of the regular non-tree arguments through every rank choice. The Jacobians cancel on returning to Gaussian coordinates. Through six ordered derivatives the marginal costs moments of degree at most twelve. The held Borel factor uses only its value.

The single cost $M^{-1}$ of Equation (2) pays for $a$. One first ratio, the fourth power for children and the first reserves fit the arbitrary loss of [Schedule (3)–(4)](overlap_schedule_step_dec26.md). Thus the full first image of $\mathcal R$ costs $C_\epsilon M^\epsilon$ per parent for any $\epsilon>0$. The first reading is at $N-1$. Translate each parent together with every offset and both lifted tests to obtain a common constant reading.

For a later ratio $L=a_s/a_{s+1}$, [Linear §§3–4](overlap_division_linear_dec24.md) stops Taylor expansion with at most six arguments on the input, counting the derivatives already applied. At six arguments the direct cost is $C_jL^{-6}$ up to the delayed errors, with $j=J_{s+1}$ the incoming schedule index. After constant extraction the scalar has zero differential by color and costs $C_jL^{-4}$ from two curvatures. Four open slots already cost $C_jL^{-6}$. For two slots use the projected flat term on the common short lift. Sum at that child root with constant tests before using absolute values. This term is exactly the sole reading $\mathcal P=P_3$ there. When it vanishes, one slot difference or another one-form costs $C_j L^{-1}$ beyond $L^{-3}$. The farthest slot displacement uses the two retained moments once.

With test length $\rho_s=b_s^2a_s$ and cover size $n$ the two-position remainder costs $C(1+n)\rho_{s+1}/\rho_s\le 4C(1+n)/L$ by [Columns (1)–(3)](overlap_schedule_columns_dec26.md). Apply the mean-value estimate for values and the derivative weights for either differentiated position or both. One derivative per position suffices. Long, contracted, forced and changed-indicator terms have the direct estimates of Columns §2 and Local §2. This proves the required $C_jL^{-4}$ per child with restricted orders on the new arrays, leaving the higher original column norms in force.

## 3. Order of the inverses

For the child sum $\mathcal T_s$ of [Products §2](overlap_schedule_products_dec26.md) and the averaged matrix $\mathcal M_s$ of Columns (4)–(7),
$$
 \mathcal P\mathcal D_s=1,\qquad
 \mathcal T_s\mathcal D_{s+1}
    =\mathcal D_s L^4\mathcal M_s
    =\mathcal D_s\mathcal L_{s+1,s}^{-1}.
$$
Using the residual $Q_s$, projected image $z_s$ and lower-level sum $r_s$ of Six (3), with $Q_N=\mathcal R$, $r_N=\mathsf w$ and $r_0=0$, gives
$$
 \begin{aligned}
 \mathcal L_{s+1,s}^{-1}r_{s+1}
   &=z_s+\sum_{\substack{0\le i<s\\\mathrm{levels}}}\mathcal L_{s,i}z_i
     =z_s+r_s,\\
 \mathcal T_s(Q_{s+1}-\mathcal D_{s+1}[r_{s+1}])
   &= Q_s-\mathcal D_s[r_s].
 \end{aligned}
$$
This works at the first step without using $\mathcal P\mathcal R$. Thereafter $L^4L^{-4}=1$. [Breaking (1)](overlap_schedule_breaking_dec26.md) and [Count §1](overlap_cubic_count_dec28.md) control products of the remaining constants on each interval. Use the larger cover reserve only on the last step to a specified level. Columns (8) gives $\|\mathcal L_{s,i}\|\le C(a_i/a_s)^{-1/2}\le C3^{-(s-i)/2}$ for $i<s$. Its geometric sum and Columns (5) give Six (4).

## 4. Full descendants and the measured comparison

Fix one site at $s$ and take all its fine physical roots. Every participating ancestor through arrival at $s$ then has its entire child sum. The displaced argument $v$ remains unrestricted even beyond that subtree. The diagonal lift evaluates $fb$ at the physical root. Summing over output anchors costs just the cover polynomial and spare weight since the distinguished site remains on the support.

After multiplying by $a$, the increment of the difference costs $C_\epsilon M^{-1+\epsilon}$. Its vacuum subtraction on each physical root is unchanged by §1. Its number left at the cut equals minus the vacuum continuation of its increment by linearity and the normalized empty coordinate. [Graph §2](overlap_local_pair_graph_dec28.md) gives the same bound including exceptional entries. At a terminal leaf use Equation (2) and the raw two-slot weight directly.

For a pure clover current [Action §2](overlap_reconstruction_release_dec27.md) and [Raw §1](overlap_breaking_multiple_contacts_dec28.md) give the initial power $M^{-1/2}$ also after moving a central derivative to the profile. With $m_s=a_0/a_s$ and $H_s=M/m_s$, Equation (3) gives, apart from the losses,
$$
 M^{-1/2}M^{-3/2}H_s^{4-3}=M^{-1}m_s^{-1}\le M^{-1}.
$$
This permits zero for its centered hit while keeping its scalar pair in $P$.

Telescope on fixed assignments with the full measured graph, separated centered probes and $J$ prescribed output columns of Equation §1. Each difference uses common first-site and clean tests. Apply the signed estimate to the pure group and its number before taking absolute values. The other replaced singles keep the $m_s^{-1}$ bound by subtraction. The untouched physical rows retain their selections. [Rows §§2–4](overlap_breaking_multiple_release_dec28.md) and [Cuts (4)](overlap_breaking_multiple_cuts_dec28.md) pay for errors and failures as in Equation §4. The actual triple numbers cost a subpower. The extra $M^{-1}$ multiplies $M^{-5J/2}$, giving the first bound of Six (2). Equation (1) and the bounded-up-to-loss ordinary pair exponential give its second bound. The local pair choices of [Pairs §5](overlap_local_pairs_dec28.md) require smooth elementary profiles.

I ran isolated exact tests with **python3 -I -B -W error**. In the donor spin matrices the six increasing-pair columns have rank six. All six charge and 36 proper pair-flip transformations agreed. On six reading and three complementary coordinates, four inputs at each depth two through eight passed 140 residual comparisons at the intermediate and final levels. The examples used noncommuting matrices, unequal child contributions and ratios 3, 5 and 7. These checks concern finite algebra only.

**HOLD** on calibration of all six responses, removal of arbitrary singles or triple numbers, limits of separate contacts, freely transported elementary labels, uniformity in the period or a grade for E07.2, E08.2, E10.2 or E12.2 under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**. Mass (4)–(5) and Tests (1) keep their specified channel and probe.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
