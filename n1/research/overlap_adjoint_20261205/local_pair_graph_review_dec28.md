# Scope review of the two local subtractions on the measured graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Local pair graph (1)–(5) and the two consequences in §1](overlap_local_pair_graph_dec28.md), blob **d4a822ddc90f02618319e2c82b346e1d887d2099**, at **14a6254e4d83ea1d011c0ad737aa0acd212c34dc**, tree **5af1201f0882ff640c15d0221bf11fa21c0ea9b0**. All 21 local references agree at this revision and input **43495768715c9ecc4e1de7f54f7b07b6c87b2f46**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, periodic gauge links, four antiperiodic spin axes, fixed smooth collar and orientation, zero angle and trivial imposed center, positive exponent, all saturations and the single original signed vacuum division. Assume the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120, including Proposition 118.6 and Lemma 118.7. Keep both selections. Take the cutoff limit at fixed sufficiently large retained level $t$ and fixed selected period $d$ before the period limit.

## 1. Descendants and the simultaneous test

Use the unmasked polynomial $Y$ of [Pairs §1](overlap_local_pairs_dec28.md), its physical–elementary numbers $P$ and equation–ordinary numbers $B$ in the original vacuum. Keep the graph and specified entries of [Transport §1](overlap_breaking_rays_graph_dec28.md). Include all prescribed centered coordinates and $J$ assigned columns in the fixed windows, preserving the permutation of every interlaced odd slot as in [Networks §§1–2](overlap_measured_networks_dec27.md). The moving local stencils are parts of their own singlets. Only the error estimates on the long pieces require expanding their positions to avoid the stencils.

Use $M=a_0/a_N$, $m_s=a_0/a_s$ and $y=x_N$. The first level $r_0$ with $m_{r_0}\ge\exp(y^{1/100})$ absorbs any fixed power of $y$ in a physical separation. For $p$ active or previously released labels a connected component at threshold $D_1$ has diameter at most $pD_1$ in site units. After a failure a child of an eligible site is at distance at least $(D-1)L_{s+1}$ from each window, where $D$ is the eligibility distance and $L_{s+1}=m_{s+1}/m_s$. This exceeds $D+pD_1$. Even if new components form, that child's component is eligible. Thus a failure forces an inspection on the next nonterminal level. After a success every still active site lies within $D+pD_1$ of a window. With no eligible component the same holds. Counting only the last parents and children of any stretch without inspections gives a polynomial in $y$ for the next inspection or terminal sites. Earlier parents are determined. There are at most $p$ successes and $p+1$ runs of failures. The initial $(C_dm_{r_0}^4)^p$ and the pattern count fit $C_\epsilon M^\epsilon$. One failure on level $s$ pays all $L_{s+1}^{4p}$ child choices by [Schedule (3)–(4)](overlap_schedule_step_dec26.md), giving (4).

Fix all sites at release and termination, including every label removed by a numerical pair. Each inspected ancestry and union of balls is then fixed on the product of the corresponding descendant sets. The indicators are the same functions of the original draws for all these descendants. Summing all descendants at once preserves the physical singleton bound [Action (2)](overlap_reconstruction_release_dec27.md) on each finer anchor. A restricted direct shift instead retains the displaced elementary site on its chain and uses [Startup §3](overlap_breaking_multiple_start_dec28.md). The final anchor lies within the connected cover of the assigned sites. A spare cover pays its possible placements. This gives (2) in the sum over anchors, including for discontinuous elementary weights.

## 2. Internal and crossing numbers

Below a common cut use [Local §2](overlap_joint_schedule_local_dec26.md) without the child count on one incoming total. For two inputs there is at most one joining. The second input's hit is bounded by its total with a spare cover. Thus [Products (7)](overlap_schedule_products_dec26.md) and the interval bounds of Pairs §3 apply also when either initial total is large. For $j$ ordinary labels in a physical–elementary pair the difference of its extracted exponent and its restricted vacuum number costs, up to an arbitrary loss,
$$
 M^{-j}m_s^{-1}+M^{-1-j}\le2M^{-j}m_s^{-1}.
$$
For two elementary labels this gives $2M^{-2-j}m_s^{-1}$. The two-equation vacuum number vanishes identically. The ordinary pair can use $M^{-1}$ for its whole numerical exponent by Pairs (5). At $s=N$ the bare direct weights are $M^{-1}$ and $M^{-2}$ for equation and ordinary shifts. [Rows §2](overlap_breaking_multiple_release_dec28.md) pays the terminal force and chain truncations. All these comparisons use the unconditional vacuum.

For distinct released or terminal components with levels $s\le s'$ the two ancestors at $s$ are farther apart than $D_1$. The two descendant sets are disjoint, so the crossing $B$ vanishes. Every connected joining through $s$, including a direct hit and the support of a newly extracted number, has spare cover at least $cD_1/b_N$ with $b_N=\lceil(\log y)^2\rceil$. Its exponential pays every fixed site power. For the two remaining singleton inputs use (2) at their **own** levels, then transport the finer by its total cost. For the physical and elementary level ratios $m_U,m_v$ this gives
$$
 M^{-1-j}(m_U/m_v)^{1/2}\le M^{-1/2-j}.
$$
A partial physical subtree has never been assigned the full signed estimate at the coarser level. A fixed crossing matching therefore factors with (5). The unmatched labels keep their original exterior order and every removed site's inspection remains present.

## 3. Several actions on the same history

Compare from fine to coarse by [Rows §3](overlap_breaking_multiple_release_dec28.md). At any current success the previously inserted finer actions and the finer inspection balls have their ancestors in different components at the current cut. Their diameters and projection displacements fit well inside $D_1$. Windows use $D$. Keep each support through scalar extraction. Drop connected mixed terms and mixed numbers only. The common clean test [Flags (3)](overlap_reconstruction_flags_dec27.md) excludes an exceptional entry with an assigned flag in the union. An assigned flag outside it, or a regular cover longer than $R$ balls, costs the corresponding spare exponential in $R/b_N$. With the radii of Rows, [Frames §3](overlap_breaking_multiple_sites_dec28.md) pays the difference for windows containing an embedded retained site. Its additional $\exp(C(1+y)\log(2+y))$, the inspection expansions and restoration of all radii fit the chosen cover gains.

The pure regular exponential acts on the ket with precisely those labels suppressed by [Integrand (1)](overlap_occupied_integrand_dec24.md). Its projected generators have zero mutual anticommutators. Keep the numerical exponential internal to the component outside this action. Telescope exact histories with the previous substitutions already made. In the raw word retain the two ordered sublists of the [Pairs review §1](local_pairs_review_dec28.md). On short moves between levels [Networks §3](overlap_measured_networks_dec27.md) gives the additional $C(1+y)$ displacement within the unused margin, so there is no cross contraction. At equal level in the same component reduce the concatenated canonical word as in [Block §3](overlap_reconstruction_tied_dec27.md) before moving adjoints left. A surviving coordinate retains its own cover. Each deletion saves two slot weights. A pure adjoint list gives the ordered exterior product of its actual columns, including the reversed right multiplication order of [Chain (4)](overlap_occupied_chain_dec24.md). The assigned $J$ columns retain $M^{-5J/2}$ up to the loss. [Cuts §3](overlap_breaking_multiple_cuts_dec28.md) pays the long moves even allowing all cross contractions there.

## 4. Charge and restoration

[Cuts (1)](overlap_breaking_multiple_cuts_dec28.md) requires isolation only for selected blocks. A separated physical singleton retains odd centered degree or has a surviving adjoint column. Either gives
$$
 m_s^{1/2}(m_{r_0}/m_s)^{7/5}
 =m_{r_0}^{1/2}(m_{r_0}/m_s)^{9/10}\le m_{r_0}^{1/2}.
$$
The $b$ supports near prescribed centered coordinates cost at most $M^{b/2}$. Every other unselected singleton is close to a remaining elementary-only increment, even if its exterior degree is zero. Such an increment with $n\ge1$ elementary labels supplies $M^{-n}m_s^{-n/2}$ beyond $M^{-j}$. The support margin and vanishing physical diameter prevent a second charge to that increment. A numerical factor needs no isolation. The common failure cost $e^{-2\mathcal S}$ with the inspection sum $\mathcal S$ of (4) pays the entire descendant count. At most $\lfloor j/2\rfloor$ exceptional ordinary pairs leave $-j+\lfloor j/2\rfloor=-\lceil j/2\rceil$. Restore $e^B$ and the Taylor replacements only on the full profiles after summing the search.

I ran isolated controls with **python3 -I -B -W error**. Two periodic one-dimensional models with six flag patterns gave 2,084,298 site-history tuples, 1,083,912 release records and 634,290 pair placements at different levels. The latter two counts are summed over the flag patterns. Restricted products and direct signed three-label pair sums agreed, retaining dummy sites. The first model exhausts the fine lattice with a smaller distance satisfying the child inequality. The second uses 46 sampled or specified sites and $D=41,D_1=1,p=3$. In 346,800 canonical word cases with a diagonal interlevel map, including 104,832 cases with an all-adjoint block, normal ordering agreed with direct application. These controls test finite counting and exterior algebra only.

**HOLD** on vanishing of the surviving equation-only coefficients, an unsubtracted limit, numbers conditioned on the graph, arbitrary extra Borel tests of the monotone entries, freely summed transported elementary labels, period-uniform constants or a grade for E07.2, E08.2, E10.2 or E12.2 under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
