# Scope review of one ordinary path on the fixed measured graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [One ordinary path (1)–(3)](overlap_completed_forest_dec28.md), blob **662224b72c0a9c638e19117d4f50bffc18bae78c**, at **0af250c04a246ef9162a590376eb2877b672ac6b**, tree **bf3b1d79f7e11ee599f7938427af88d3e2db1ef2**. All 19 proof pins agree at this revision and corrected input **03dc20255910a1c78fa128c71eb5be8e3b9f642d**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four antiperiodic spin axes, periodic links, fixed smooth collar and orientation, trivial imposed center, zero angle, positive exponent, all saturations and one original signed vacuum division. Assume the cited adjoint estimates and [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120 including Proposition 118.6 and Lemma 118.7. Use the increasing schedule, both selections, sufficiently large fixed output level $t$, fixed selected period $d$, cutoff before period. Use one continuing physical row and the stated scalar entries with one extra ordinary path, either its centered letter or its one designated direct shift. Use [Networks §1](overlap_measured_networks_dec27.md) with joint rotation of the full exterior output and its history $A$. Hold every argument of the [fixed graph](overlap_joint_schedule_limits_dec26.md) $W_0$ fixed in this projection.

## 1. Order of the signed restrictions

At fixed positions retain the full mixed, birth and ordinary fine factors of [Near (1)](overlap_local_ward_incidence_dec28.md), its equation correction and its ordered shifts. Internal color contractions precede root rotation. An exposed singleton root must be a fixed exposed end or another root. A turn or a fully contracted terminal cannot expose color. [Endpoint §§1–2](overlap_measured_endpoints_dec27.md) uses run ends too for the separate terminal test. A physical hit supplies no witness. A path paired with a local column can itself be included among the variable paths, as its column transforms at the contracted terminal and its local stencil costs only a fixed window. Include every other scalar and gauge position in the fixed list. Apply these tests on the signed coefficient. Expand the truncated physical positions separately for the free-stretch errors, then restore the surviving physical sum. The tests leave its masks unchanged.

With $a=a_N$, $M=a_0/a$ and $y=x_N$, [Transport (1)](overlap_breaking_rays_graph_dec28.md) costs $C_\epsilon M^{1/2+\epsilon}$ for a centered letter. For a direct shift [Paths §2](overlap_unmasked_paths_dec28.md) gives the same bound by fixing its site and summing the root and offsets, using Transport on the remaining coordinates. The ordinary $\sqrt a$ pays the half power in both. Up to arbitrarily small losses, [Count §§1–3](overlap_local_ward_count_dec28.md) now gives
$$
 aM^{1/8},\qquad a^{7/4},\qquad a^2 M^{1/4},
 \qquad a^2(a^{-4}a^{9/4})^{1/2} M^{1/8}.
$$
These cover an ordinary fine scalar, an extra ray, a scalar with local partner and a noncancelling scalar ray with extra grid path, respectively. The last exceptional volume is uniform in all grid positions. Equal-anchor transports cancel in the supplied color metric with their spin transitions retained. At fixed remaining positions remove the nonaxial representatives and repeat the tests on the resulting original marginal. [Count (1)](overlap_local_ward_count_dec28.md) and the polynomial number of surviving sites now give the inverse square $h^{-2}$ of the extra tree side $h$ in bonds. This pays $M^{-1/50}$ for $h\ge M^{1/100}$.

For two four- or six-run prescriptions first resolve the fixed cells, of bounded count at their fixed positive widths. Their corners are fixed throughout each intersection. Thus for a smaller extra tree the exposed-root list is independent of that pair site. Even summing all $h^4$ tree sites costs only $h^2\le M^{1/50}$. This pays against the $C a(1+y)^C$ volume of [Nested §4](overlap_measured_nested_dec27.md). For a tree against one prescribed extra, the extra ordinary tree can move with the pair site. Its total length at most $4 M^{1/100}$ still leaves a stretch of $\lceil y^6\rceil$ in the chosen time interval of length at least $M^{1/4}/3$ outside the other exceptions. The counting square norm on the paired tree gives, apart from polynomial factors,
$$
 M^{1/50} a^2(a^{-4}M^{-1/4})^{1/2}=M^{-21/200}.
$$
This order of summation permits the new exposed roots to depend on the paired tree corner. The surviving [Table §1](overlap_joint_schedule_table_dec26.md) extra connectors run on fixed positive grids.

## 2. A connector across the vacant interval

At fixed widths let $u,w$ be the smaller and larger sides, $Y$ the smaller corner and $X$ its unique larger ancestor. Keep all other scalar and stencil positions fixed. The two budgets of [Schedule §5](overlap_joint_schedule_limits_dec26.md) give counting square bound one for each normalized root array in [Count (1)](overlap_local_ward_count_dec28.md), including the within-cell suprema. For $X=Y$ use Cauchy–Schwarz on the two connector weights. For $X\ne Y$ and $Y$ equal to the extra root use
$$
 \sum_{\substack{Y\\\mathrm{smaller\ corners}}}
 |w_{u,Y} w_{h,Y} w_{w,X}|
 \le
 \left(\sum_{\substack{Y\\\mathrm{smaller\ corners}}}|w_{u,Y}|^2\right)^{1/2}
 \left(\sum_{\substack{Y\\\mathrm{common\ roots}}}|w_{h,Y}|^2\right)^{1/2}
 \sup_{\substack{X\\\mathrm{larger\ corners}}}|w_{w,X}|\le1 ,
$$
where the left sum uses only common roots, or zero extension. Otherwise the exposed list restricts $Y$ to polynomially many choices. In the first and last cases the extra singleton still has only polynomially many roots at fixed pair site. In all three cases its terminal count is polynomial at fixed scalar placements. Dropping conditions only after these signed restrictions gives $u^4u^{-2}w^{-2}=(u/w)^2\le M^{-2\gamma}$ for the gap $\gamma$ of (2). The shared birth adds at most $d/2$. The argument uses neither a sum of absolute single root weights over the whole grid nor a multiplicity of larger corners for a given $Y$.

## 3. Long intervals and the surviving forest

At fixed positions [Widths (1)](overlap_division_widths_dec25.md) supplies bounded singlet stencils of fixed radius in their own grid. Each lower stencil uses $O(M^\alpha)$ fine bonds for the lower exponent $\alpha$ of (2). It stays whole even where links are shared. After cancellation of the upper common descents use the actual upper grid of side $h'$ and the collinear subdivisions of [Averages §3](overlap_reconstruction_averages_dec27.md). Off-grid axial representatives have private interiors on the common lift. For an interval of length at least $M^{\alpha+\gamma/2}$ the exclusions leave a piece of length at least $c M^{\gamma/2}/(1+y)^C$. [Source §2](overlap_coincident_marks_source_dec26.md) and [Passage (1)](overlap_microscopic_marks_passage_dec26.md) allow all complementary arguments. All uses of a common interval see one fundamental Haar product, inverted on reversal. The original remaining marginal survives each step. Polynomially many uses in $M$ are allowed by increasing the error power first.

The short intervals meet distinct fixed polygon vertices, with at most one per vertex since $2 M^{\alpha+\gamma/2}<h'$ eventually. Each upper grid endpoint is a lower cell root. A short interval within its cell is exactly the successive digit path along one axis, including on the chosen lift at a periodic cut. Across two cells it joins different components. Separate such joins involve disjoint cells. No auxiliary descent to a polygon vertex is read on $W_0$.

Keep fundamental products on the endpoint forest of [Forest §1](overlap_division_forest_dec25.md). Interior rotations cancel on each product even when fine bonds are shared. At fixed original links, the change from independent site rotations to one rotation per component root and the transformed edges preserves product Haar by leaf integration. Conditional on these edges the rotation at any terminal is a left and right translate of the still free component rotation. Detaching only the ordinary matrix leaves one terminal adjoint for either ordered term, including a zero-length path. The transformed ordinary matrix, the scalar transports and the short measured products are fixed in the conditional integral. The gauge stencils and projected output reading are invariant there. The single adjoint averages to zero. This gives (1) with $c=\min(1/100,\gamma)$ using the smallest permitted gap for the fixed list.

In isolated exact checks with **python3 -I -B -W error**, I checked 6,640 parent edges and 22,272 axial intervals, including 5,568 seam crossings. Two overlapping-link examples on the quaternion subgroup of SU(2) gave 524,288 rotation tuples and 262,144 conditional terminal checks with zero adjoint sum. I also checked 2,046 width placements and 48 root-weight inequalities. These checks concern finite algebra and counting only.

**HOLD** on arbitrary unprojected output tests, auxiliary descents, several unpaired paths, equation shifts, period uniformity and any grade for E10.2, E07.2, E08.2 or E12.2 under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
