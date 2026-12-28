# Scope review of the local output multiplication at overlapping Ward supports

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Local output (1)–(6) and the stated partial sum in §6](overlap_local_output_dec28.md), blob **ea9c8694dc398bed5c51e71ee6aa00da617b714b**, at **c3d12154873e21dcc3c39a8d3b0ee7894713d34b**, tree **56b96b26006a44654575bb9de6f988b88dcd4b23**. All 19 local references agree at this revision and input **6bb3f482103e21da69770957acb6b76dc9acde1c**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic gauge links, four antiperiodic spin axes, fixed smooth collar and orientation, zero angle and trivial imposed center, positive exponent, all saturations and the single original signed vacuum division. Assume the cited adjoint results and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120, in particular Proposition 118.6 and Lemma 118.7. Keep both selections. Take the cutoff limit at fixed sufficiently large retained level $t$ and fixed selected period $d$ before the period limit.

## 1. The identical signed sum in the two bounds

Use spacing $a=a_N$, scale ratios $M=a_0/a$, $m_s=a_0/a_s$ at level $s$, and running parameter $y=x_N$. Keep the smooth separated physical rows $U$, including clover currents, the prescribed centered coordinates away from $U$ and the $p$ selected odd groups, each separated from all other coordinates outside it. Use the measured graph, specified transport entries, retained history and full exterior vector of [Transport §1](overlap_breaking_rays_graph_dec28.md). Keep $j$ assigned columns. Extract $a^o$ for the $o$ ordinary local multiplications. With at least one summed local multiplication, expand all but one at fixed sites. Each such expansion costs, by [Retained (7)](overlap_joint_schedule_variation_dec26.md),
$$
 C_\epsilon y^C M^4 M^{-3/2}M^{-5/2+\epsilon}
 =C_\epsilon y^C M^\epsilon .
$$
All losses may be chosen smaller first for the fixed list.

Use the union of balls about the actual points of each group. Near a single support, the main graph readings of Transport §§2–4 and the short component outcomes of [Frames §§2–3](overlap_breaking_multiple_sites_dec28.md) can be chosen before the last site $v$. Its equivariant stencil contracted with its adjoint is a singlet even at an overlap. Stencil exclusions for the working bonds are needed only in errors where all positions may be expanded. This leaves one common gauge draw and no outcome recording $v$.

Use [Rows (2)–(3)](overlap_breaking_multiple_release_dec28.md) starting at the first $r_0$ with $m_{r_0}\ge\exp(y^{1/100})$. Include every window site in the deterministic distance test. At a first eligible site $u$ on level $r$, the margin $D$ to the window ancestors implies a descendant margin at least $(D-1)m_s/m_r$ on level $s>r$ by centered blocking. Thus fixing $r,u$ and the designation restricts $v$ just to $E_u$ of §2. The other supports have a fixed margin and their first choices are unchanged. For fixed inspected ancestry, the success and failure indicators remain the same functions of the draws on all of $E_u$. Every descendant of a successful site enters with its original profile. At the terminal level $N$ keep the separate designations of last failure and never eligible. Hence summing the restricted local row and summing the fixed-site expressions give the same ordered coefficient before variation.

For each fixed $v$ the additional column contributes $M^{-4}$ including its coefficient. It leaves before odd selection by [Cuts (4)](overlap_breaking_multiple_cuts_dec28.md). Every physical row is then selectable. The price $m_s^{1/2}$ at its success or terminal level times $(m_{r_0}/m_s)^{7/5}$ leaves $m_s^{-9/10}$ up to the first-level loss. [Count §1](overlap_cubic_count_dec28.md) supplies $M^{-3p/2+\epsilon}$ with no nearby centered-coordinate penalty. This gives the first part of (3) after (2), including terminal leaves.

## 2. Projection, charge and the restricted row

At a successful cut, $D$ exceeds the support and displacement bounds of Cuts §3 and the interlevel $C(1+y)$ bound of [Networks §3](overlap_measured_networks_dec27.md). Thus short projected moves of the restricted adjoints past intermediate slots have zero cross anticommutator. At $N$ the adjoints already precede all microscopic centered slots, including a coincident terminal leaf. For degrees and covers bounded by $y^B$ and displacement cutoff $y^{B'}$ with $B'>B+4$, expand the site in the tail. The Cuts §3 reserve at cover radius $b_s$ is
$$
 \exp\!\left(-c y^{B'}/b_s+C y^B\log(2+y)+C y S_N^{3/2}\right).
$$
Here $S_N$ is the final inspection parameter. This pays the site count, all lost powers of $M$ and $e^{-y^2}$ even admitting all cross contractions.

Split chirality first. For the restricted row $F$ of §1, charge matrix $C$, $f=FC^{-1}$ and spin partner $f'=\bar f J_{\rm spin}$ of [Readings (2)](overlap_local_ward_readings_dec28.md), the pair with chirality $\sigma$ has order $\sigma(f'X^\dagger)(fX^\dagger)$ in one complementary factor. Both directions use $E_u$. With radius $a^{-4/5}$ each, the site power is $3/2-4/5=7/10$. For $k'=1,2$ pure directions the per-anchor bound of Readings (3) on level $l$ is
$$
 Q^{2k'-1}(M/m_l)^{3k'/5} a^{7k'/10},
 \qquad \log Q/\log M\longrightarrow0 .
$$
The endpoint loss $Q$ fits the hit $a^{1/11}$ since $7/10-3/5=1/10>1/11$. A singleton has odd degree and the pair has charge two modulo four. Neither gives a pure scalar.

Root every mixed total sum at a prescribed pair, block or inspection as in [Columns §3](overlap_breaking_multiple_columns_dec28.md). Other pure local inputs cost their hits. An inspection on pure local entries adds at most $Cy^C a^{1/11}\exp(4S_l^{3/2})$ tending to zero by [Schedule](overlap_schedule_step_dec26.md). Keep the near block unselected, including its mixed extracted numbers. For every other block and all selected groups the separation holds on all of $E_u$. Through $r_0$ the spare cover pays forbidden connected increments and newly extracted numbers while retaining their sites and inspection weights. Disjoint products survive. [Parity §2](overlap_unmasked_parity_dec28.md) and Count §1 then apply on each selected group with its own labels and neutral inspections. The other blocks retain Cuts (1). Taking the square root gives $a^{4/5}$ from the inverse radii. The unselected block costs $m_s^{1/2}$ by Rows (4). This proves the second bound in (3).

## 3. First-site count and the stopped group

For fixed $r$ and designation, count $u$ at each $v$ by Rows (2), obtaining (4) including the initial and never eligible cases. For fixed levels the inspection sum $\mathcal S$ in (2) pays the descendant count $Cy^C e^{\mathcal S}$ since one failure on level $i$ covers all $L_{i+1}^{4|U|}$ choices with $L_{i+1}=m_{i+1}/m_i$, except at boundedly many insertion levels. The two powers $5/6,1/6$ of (3) and Hölder over the first sites give
$$
 M^{-2/15}m_s^{-2/3}
 \left(\sum_{\substack{u\\\mathrm{first\ sites}}} M^{-4}|E_u|\right)^{5/6}
 (C_dm_r^4)^{1/6}
 \le C_\epsilon M^{-2/15+\epsilon}(m_r/m_s)^{2/3}.
$$
Here $-(9/10)(5/6)+(1/2)(1/6)=-2/3$ and $s\ge r$. In the complement the second bound alone suffices.

Near one selected group the fraction within $M^{-1/20}$ of its constituent points costs $C M^{-1/5}$ by four-dimensional counting. Use the fixed-site bound there. Else stop this group's charge gain at the first $l$ with $m_l\ge M^{1/10}$. Through that level the separation in site units is at least $c M^{1/20}$ and the spare cover pays the difference estimate of Cuts (3). Use the sharp Count §1 product on this shorter range. Earlier numerical extractions have even count of this group's pair labels. Freeze the weight of Parity (4) at $l$ on the parity of these labels alone. On disjoint label sets the parity of the union is at most the sum of the parities. Thus later mixed numbers keep the weight even when their charge changes. Other selected groups and blocks remain separated from both this group and the local directions through $r_0$. The only loss after the square root is bounded by $C_\epsilon m_l^{3/2}M^\epsilon$, with $m_l\le Cy^C M^{1/10}$. The extra power is $M^{-4/5+3/20}=M^{-13/20}$. Both regions suffice for (1).

## 4. Coverage of the original expression

Use [Raw (1)–(2)](overlap_breaking_multiple_contacts_dec28.md) in its actual order and enlarge [Local contacts §1](overlap_local_cubic_rows_dec28.md) by allowing local output multiplications. Count ordinary and equation direct shifts together when identifying multiply hit occurrences. Keep every local direct hit on such an occurrence. In the new terms extract $a^{j'+o}$ with $j'$ the number of ordinary distinguished shifts. At any further unpaired transported path the fixed-site local singlets supply no endpoint witness. Their finite stencils can be avoided in the errors of [Paths §§2–4](overlap_unmasked_paths_dec28.md). The assigned column powers pay their site counts, retaining the $a^{1/5}$ estimate at the genuine $Ca^2$ transported widths.

Otherwise fix scalar and gauge sites, roots and relative offsets. Each double gives one separated singleton and each triple gives none. The bounded scalar budgets and summable kernel envelopes leave the last local multiplication index free. Thus (1) cancels the entire $M^{3p/2}$ root price from Count (2), yielding (6) including $p=0$ and no hits. The comparison with actual local pair means retains $C y^{-1/30}$.

I ran isolated checks with **python3 -I -B -W error**. On one-dimensional periodic levels of sizes 7, 21, 105 and 315, moving and fixed stencils with five inspection patterns gave 496,125 site-history triples and 4,946 matching signed factorizations across all ten level pairs. Groups of sizes 3, 3 and 1 with two local directions gave 512 complementary selections and 19,683 disjoint products satisfying the parity identities. The exponent checks used exact fractions. These controls concern finite algebra and counting only.

**HOLD** on absolute summation of sitewise variations, postselection on fine stencils, arbitrary extra Borel observations of ray products, isolated local direct hits, summed ordinary centered local insertions, unrestricted moving counting balls, period-uniform constants or any grade for E07.2, E08.2, E10.2 or E12.2 under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
