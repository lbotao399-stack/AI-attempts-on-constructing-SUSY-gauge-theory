# Scope review of the continuing row beside one centered letter

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Centered (1)–(5)](overlap_completed_centered_dec28.md), blob **fd7c8717c107e304efd44ab1954b0f9909ca03cc**, at **03dc20255910a1c78fa128c71eb5be8e3b9f642d**, tree **46859764d87763f38330068480ca93f9789216c6**. All 12 proof pins agree at this revision and input **a300d4d1f3d72b24d22c48792fa481c6216896be**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four antiperiodic spin axes, periodic links, fixed smooth collar and orientation, trivial imposed center, zero angle, positive exponent, all saturations and one original signed vacuum division. Assume the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120 including Proposition 118.6 and Lemma 118.7. Use both selections, sufficiently large fixed output level $t$, fixed contact level $q$ and fixed selected period $d$, cutoff before period. Keep one indicated row $U$ and one ordered centered coordinate at the fine site $v$. There is no direct shift on this coordinate.

## 1. Linearity and reserves

Take the entire test difference of [Near (8)](overlap_local_ward_incidence_dec28.md) before using its result as profile $f$ of a current. The original row is linear in each microscopic profile value by [Breaking §1](overlap_schedule_breaking_dec26.md). Keep an allowed root mask on its whole site row. The one-label coefficient of the fixed integration is linear through the regular and exceptional arrays together and has zero scalar by parity. The [Rows §§2–3](overlap_breaking_multiple_release_dec28.md) signed comparison uses the smooth profile with all descendants. Only its pure singleton is split.

Write $a=a_N$, $M=a_0/a$, $m_s=a_0/a_s$, $L_r=m_r/m_{r-1}$ and $y=x_N$. At a success level $s$, every descendant subtree fits in a common spin chart. A smooth unit cutoff of fixed width translated in this chart has uniformly bounded norms. Each difference in (2) is constant on the corresponding level-$r$ subtree. Apply [Action (2)](overlap_reconstruction_release_dec27.md) there, with the actual seam signs. It costs $C_\epsilon M^\epsilon m_r^{1/2}$ before multiplying by the difference. [Graph §2](overlap_local_pair_graph_dec28.md) absorbs the anchor sum from a spare cover through the assigned site.

[Local §2](overlap_joint_schedule_local_dec26.md) propagates a single odd singlet in total anchor cost at $C_jL_r^{-7/2}$ per step of index $j$. The six derivatives and two moments suffice. Use the pre-ratio product of [Pairs §3](overlap_local_pairs_dec28.md) and request the enlarged output reserve on the last step as in [Equation §3](overlap_local_equation_rows_dec28.md). The old reserve does not accumulate. For $r=N$ the fixed-root push costs $C_\epsilon M^{1/2+\epsilon}$ and [Step (3)–(4)](overlap_schedule_step_dec26.md) pays the missing $L_N^{7/2}$. The descendant count occurs once, giving
$$
 \left(\frac{m_r}{m_s}\right)^4
 \left(\frac{m_s}{m_r}\right)^{7/2}
 \frac{m_r^{1/2}}{m_{r-1}}
       =L_r m_s^{-1/2}.
$$
The level sum costs an arbitrary power loss. The resulting two terms are $m_s^{1/2}|f(a_s o_s)|$ and $m_s^{-1/2}$ for site $o_s$. Terminal leaves use the fixed-root bound directly with the chain and weighted-face truncations of Rows §2. No success uses a truncated singleton.

## 2. Stopping the separated bound

If $f(av)=0$, let $l$ be the periodic distance from the site to $av$ in units of $a_0$. Put $T=\exp(y^{1/100})$ and take $r_0$ first with $m_{r_0}\ge T$. For $m_sl<T$ the first term costs at most $C_d Tm_s^{-1/2}$. Otherwise choose $\sigma$ first from $r_0$ with $m_\sigma l\ge T$. Even for $\sigma=r_0$ one has $m_\sigma l\le C_d T L_\sigma$ by the fixed period.

Use the proof of [Cuts §§2–3](overlap_breaking_multiple_cuts_dec28.md) only through arrival at $\sigma$. Ancestor errors, retained covers and short displacements consume less than half the distance $m_r l$ on that interval for sufficiently large $N$. This holds also on a truncated microscopic leaf. Delete only connected meetings with the extra coordinate, including at numerical extraction. The spare cover gives $\exp(-cT/b_N)$ with $b_N=\lceil(\log y)^2\rceil$. Keep the inflated neutral failure radii and continue below $\sigma$ without further deletions or increases. One complementary reading has odd pair count and keeps charge two modulo four above the stop. The $14/5$ radius exponent gives $7/5$ after Cauchy–Schwarz. A surviving adjoint has the stronger $m_s^{-5/2+\epsilon}$ bound. At $\sigma=s$ the required gain is one. Thus
$$
 m_s^{1/2}l(m_\sigma/m_s)^{7/5}
 =m_s^{-1/2}(m_\sigma l)(m_\sigma/m_s)^{2/5}
 \le C_d T L_\sigma m_s^{-1/2}.
$$

Use the full graph reduction of [Transport §§2–4](overlap_breaking_rays_graph_dec28.md) with [Frames §§2–4](overlap_breaking_multiple_sites_dec28.md). Keep the pinned windows in the signed comparison, then reassemble the bounded tests before the absolute readings. No singlet gain is taken on an open observed color. Failure prices pay every descendant count, including the last descent to $N$. First eligible counts, never eligible leaves and level choices cost at most a polynomial in $y$ times $(1+m_{r_0})^4$. This fits $C_\epsilon M^\epsilon$ for every $\epsilon>0$. The difference in (1) vanishes at $av$ in the stated lift. Multiplication by $\sqrt a=\sqrt{a_0}M^{-1/2}$ gives (1). For clover use the unsubtracted $m_s^{-1/2}$ of [Raw §1](overlap_breaking_multiple_contacts_dec28.md) directly.

In isolated exact checks with **python3 -I -B -W error**, 21 two-step four-dimensional signed sums over 137,781 fine roots agreed with their descendant telescopes, and reversing the noncommuting test maps changed all 21. I checked 84 costs in (3), 601 near and 5,573 separated placements including 1,156 ties, 43,690 odd partitions and 4,095 first-clean patterns. These check finite algebra and counting only.

**HOLD** on boundedness or convergence of the diagonal value, direct shifts, arbitrary composite contacts, period uniformity and any grade for E10.2, E07.2, E08.2 or E12.2 under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
