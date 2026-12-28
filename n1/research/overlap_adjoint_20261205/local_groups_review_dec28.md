# Scope review of separated odd groups with freely placed local labels

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Groups (1)–(4)](overlap_local_groups_dec28.md), blob **1e74e69ee5cb73bd6d1e0c0e6728190636b4dada**, at **304f38a11f0d1a710da576e290172ed58fd1b3ce**, tree **2eab510b56b1a970bcb38632e869e61cd34e23e5**. All 11 local references agree at this revision and input **520461cc515b1f19e80e5ae788994bfef009235a**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic gauge links, four antiperiodic spin axes, fixed smooth collar and orientation, zero angle and trivial imposed center, positive exponent, all saturations and one original signed vacuum division. Assume the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120, including Proposition 118.6 and Lemma 118.7. Keep both selections and the cutoff limit at fixed sufficiently large retained level $t$ and fixed selected period $d$ before the period limit.

## 1. Lists and stops

Use the extra centered list of [Graph §1](overlap_local_pair_graph_dec28.md) with no direct shifts on it. The terminal fine adjoints start to the left of the whole centered word by [Pairs §2](overlap_local_pairs_dec28.md). They leave as exterior multiplications in their given order. A repeated centered coordinate kills that word. No contraction through a probe is needed. The prescribed $J$ columns retain $M^{-5J/2}$ up to the allowed loss, where $M=a_0/a_N$.

For an intermediate action the probes were windows in the search. [Cuts §3](overlap_breaking_multiple_cuts_dec28.md) and Graph §6 exclude cross contractions on the retained displacements. Internal reductions of overlapping actions at one release leave the probes untouched. The long tails pay any fixed missing power. These statements include a terminal local site equal to a probe.

With $m_r=a_0/a_r$, $y=x_N$ and $r_0$ the first level with $m_{r_0}\ge\exp(y^{1/100})$, every retained block has vanishing physical diameter. Choose stops only after the signed descendant sums. For a selected group take the largest level $s$ of a nearby elementary block, or $r_0$ if absent. Through arrival at $s$ all previously inserted foreign blocks are far. The new ones enter after the stop. At $s=N$ this permits immediate contact without any gain. Keep degree-zero marked entries in this test. Extracted numbers, including crossing pairs, use no such test.

## 2. Simultaneous gains and errors

In either complementary reading retain the individual pair labels of [Parity §2](overlap_unmasked_parity_dec28.md). A connected meeting with an outside coordinate or block is forbidden while either selected group remains active. Apply this also to the selected physical singletons through $r_0$. The two assigned positions in any forbidden term are at distance at least $c m_r$ at their meeting level $r$, including at extraction. No distance inside a group is used.

For the first deletion use the original scaled label radii without the parity increases. Keep the failure radii of [Flags (3)–(6)](overlap_reconstruction_flags_dec27.md). With $b_N$ the fine cover radius and $\mathcal S$ the sum of inspection prices, Cuts (3) and the difference estimate give
$$
 C y^C\exp(-c m_{r_0}/b_N-2\mathcal S).
$$
The finitely many new block steps cost only powers of $y$. This error pays every final fixed power of $M$. Products of separate entries are kept. The inspection variable is idempotent with radius at least one, so sharing it costs no independent failure estimate.

Until the stop, odd pair parity within the group implies charge two modulo four. No odd numerical extraction can occur. Root at one odd input, summing all others by hits. For $L_r=m_r/m_{r-1}$ and index $J_r$, [Mixed (4)](overlap_reconstruction_windows_dec27.md) and [Count §1](overlap_cubic_count_dec28.md) give the ordinary multiplier
$$
 2C_{J_r}L_r^{-3}+p_{r-1}x_r^{-1/4}+2e^{-S_r^{3/2}}
 \le (2C_{J_r}+1)L_r^{-3},
$$
where $p_{r-1}$ and $S_r$ are the step polynomial and flag parameter of [Step §1](overlap_schedule_step_dec26.md). The pre-ratio product on any subinterval costs $C_\eta M^\eta$ for every $\eta>0$. Including insertion steps leaves $C_\eta y^C M^\eta(m_s/M)^3$ times the initial allowance.

Thus Groups (2) fits the small norm at arrival. A connected entry carrying any still active group cannot carry an earlier stopped group's weight, by the deletion rule. This holds also for active selected singletons and among groups stopping together. After a stop, odd times odd becomes even and every weight is at least one. Hence the weights multiply submultiplicatively through later meetings and extractions, extending [Output §5](overlap_local_output_dec28.md) to all the stops. An odd group has odd pair count in exactly one complementary reading. The common-failure Cauchy–Schwarz bound gives $(m_s/M)^{3/2}$ up to losses.

## 3. Payment

With no nearby block $m_{r_0}\le L_{r_0}\exp(y^{1/100})$ costs a subpower. Otherwise use Graph (2) for the chosen block with $n\ge1$ local labels including $j'$ ordinary ones,
$$
 M^{-n-j'}m_s^{-n/2}(m_s/M)^{3/2}
 =M^{-3/2-j'}(m_s/M)(M^{-1}m_s^{-1/2})^{n-1}
 \le M^{-3/2-j'}.
$$
At $s=N$ the left side is $M^{-3n/2-j'}$. The fixed margins keep every chosen block distinct from those charged for unselected physical singletons. The selected singletons retain $m_s^{1/2}(m_{r_0}/m_s)^{7/5}\le m_{r_0}^{1/2}$. [Rows §4](overlap_breaking_multiple_release_dec28.md) and Graph (4) leave $e^{-\mathcal S}$ after the count. For $j$ ordinary labels at most $\lfloor j/2\rfloor$ numerical ordinary pairs lose one inverse power each. This gives the exponent $b/2-5J/2-\lceil j/2\rceil-3p/2$ in (1), with $b$ nearby physical supports and $p$ selected odd groups. Each smooth pair error in Pairs §5 consumes at most one ordinary label and gains one inverse power. Restoring $e^B$ permits dropping the ordinary gain.

I ran isolated exact tests with **python3 -I -B -W error**. These checked 114,576 terminal words and states on four modes, 32,768 complementary assignments with three groups and four possible stops including ties, 157,464 disjoint parity products and 32,724 rational exponent cases. These are finite algebra checks only.

**HOLD** on freely summed transported labels, limits of the single-hit coefficients, period uniformity or a grade for E07.2, E08.2, E10.2 or E12.2 under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
