# Scope review of simultaneous measured rows with shared adjoint rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, proof author.
OpenAI Codex GPT-6 /root/folded_review, distinct same-family internal AI reviewer, 28 December 2026 UTC.

**Scientific ACCEPT** for [Transport (1)](overlap_breaking_rays_graph_dec28.md) and [the fixed-anchor limit (1) and §4](overlap_breaking_rays_contacts_dec28.md) under the stated inputs. **HOLD** on inferring full E07.2, E08.2 or E10.2 solely from this packet. I make no grade decision.

I reviewed the four additions at **56d202474629cef78ef7c7595167378973b7e649**, tree **4b7c165f559312a15e3bdbac74ac6fcc2cb46fae**, parent **09e38c136e0f457583a23ee89ebf457542ad5d99**. I did not author the proofs. The 37 local references with object pins resolve to 25 distinct notes. The 22 earlier notes agree at the stated input **59a83ec706e6ebdb779475e105e82b3679de1201**, parent and reviewed commit. I took the cited estimates including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and 118–120, as analytic inputs. I reviewed the [separated rows and grid case](breaking_multiple_review_dec28.md) previously.

Keep the selected massless SU(2) adjoint Majorana half-overlap with periodic gauge links, four antiperiodic spin axes, zero angle, trivial imposed center, fixed smooth collar, positive exponent, original orientation, saturated coefficients and a single original vacuum division. Retain the almost-every-coupling and zero-energy selections. The cutoff limit precedes the selected period limit.

## 1. Signed classes and a successful chart

In [Rotation (1)–(4)](overlap_breaking_rays_rotation_dec28.md), equal nonempty signed rows determine identical ordered chains on the common lift. Partial chains cut by the same layers therefore preserve the class invariants even when distinct classes agree after cutting. The inverse of a left variation is a right variation with the negative generator. In $T^{-1}\partial T$ for the tensor $T$, the forward and backward generators thus have opposite signs with possibly different conjugations. A graph identification of two simple factors requires an automorphism. Unequal supports contradict injectivity, and a sign disagreement requires a negative adjoint rotation, which reverses the sign of a nonzero bracket relative to its image. Pairwise surjectivity gives the full direct sum by the ideal argument. The common kernel is precisely the range of the class Haar projection $P$. Compactness applies to the finitely many signed column systems and their independent conjugators at fixed tensor degree.

For the successful chart use [Conditional (2)](overlap_division_conditional_dec25.md) and [Schedule §3](overlap_joint_schedule_passage_dec26.md) at fixed first output, reference choices and later fields. In a Euclidean three-ball of radius $\delta_j/\sqrt\beta$ with $\beta$ the fine inverse coupling and $j$ the schedule index, radial integration gives mean square radius $3\delta_j^2/(5\beta)$. The centered linear variance on the product minorant uses $\delta_j^2/(5\beta)$ per coordinate. The centered remainder costs at most $C_k\delta_j^2/\beta$ in norm for $k$ paths. Only a bounded number of charts enter each such minorant. This gives (2) with a delayed positive rate. The integral identity [Segment (2)](overlap_division_passage_dec24.md) uses the first derivative bound for the whole matrix, valid after averaging any subset of the other variables. Each centered difference vanishes on $P$ on both sides.

## 2. The signed integral and the number of cuts

In [Layers §§1–2](overlap_breaking_rays_layers_dec28.md) orient along the current axis first. All factors of an interval are then consecutive on each path. The common lift has the required margin as in [the physical tags](overlap_antiperiodic_tags_dec25.md). With $a=a_N$, $y=x_N$, $H=\lceil y^4\rceil$ and $m=\lceil y^{1+1/128}\rceil$, the selections cost at most $C_k y^{6+1/128}$ complete intervals plus $C(1+H)$ per fixed exclusion. This fits $\lceil y^9\rceil$. A gap of $400H$ layers leaves at least $200H$ fine units before window allowances.

Use the conditional product law only on the gauge variables. For one successful group the sum of derivative multipliers costs at most
$$
 \frac{C'_j}{\beta}
 \sum_{\substack{1\le l\le m\\\mathrm{intervals}}}
      (1-c'_j/\beta)^{l-1}
 =\frac{C'_j}{c'_j}\big(1-(1-c'_j/\beta)^m\big).
$$
A failed group keeps its contraction and costs a sum over at most $C'_j m$ actual events. Restore the chart masses before dropping restrictions. [Passage (2)](overlap_microscopic_marks_passage_dec26.md) with [Source §2](overlap_coincident_marks_source_dec26.md) applies to at most $\lceil y\rceil$ probes, one derivative of the entire marked ket including the moving columns or one event per group. No other multiplier depends on that group's differentiated variable. The group cost $y^{-1/32}$ yields $y^{-\lceil y\rceil/32}$, paying every fixed power of $1/a$.

The minimal complete prefix loses at least one pattern on deleting its last layer. With $r$ patterns and $L=\lceil y^9\rceil$, there are fewer than $L$ such last layers and at most $L$ recursive calls at a failed split. This gives the stated bound $(2L+2)^{r+1}$. Integer layers reduce dimension and half-integer layers use at most one bond per path. For a protected axial interval the ends of each intersection must also be cuts. This ensures the protected path crosses the whole open gap along that interval. Every other portion in the gap used for averaging misses its bonds. Distinct children have disjoint bond sets. To test one error, hold earlier auxiliary rotations fixed, transpose on reversed occurrences and use orthogonality of the remaining products on each side. There is one bounded color cost per error even with polynomially many cuts.

## 3. Joint Borel tests

[Graph §3](overlap_microscopic_marks_graph_dec26.md) and [Networks §4](overlap_measured_networks_dec27.md) supply a run of length at least $c a^{-3/4}$ away from the other representatives and polynomially many protected straight readings. Each added monotone path intersects this line in a single interval per lift. Cutting at these ends leaves a subrun of length at least $c_k a^{-3/4}$ read wholly or missed by each added path.

For a single Haar variable on that subrun, the product of added entries lies in $V_k$ of Transport (2), also after inversion and two fixed translations. Orthogonal projection in the one representative variable therefore preserves the integral against these entries. Identical occurrences use the same argument in the test. Boundedness of the projection on bounded sections follows from its finite basis. The number of projected representatives is fixed. Only the error uses [the truncated expansion](overlap_breaking_multiple_release_dec28.md) at all individual physical and local positions. The new measured test is independent of those summation sites. This permits signed reassembly before [Frame (1)](overlap_breaking_multiple_sites_dec28.md) or [Columns (1)](overlap_breaking_multiple_columns_dec28.md). The arbitrary Borel dependence concerns the original observations and retained arguments. The additional monotone paths enter at fixed adjoint degree.

## 4. Anchors, witnesses and contacts

Keep every embedded site at the fixed retained level among the exposed ends. The other root rotations leave the full retained test unchanged. The turns of a through path contribute to [terminal witnesses](overlap_measured_endpoints_dec27.md), with no exposed root there. The crossing argument splits the other walks jointly and frees each whole crossing interval beyond the chosen terminal site before averaging the last single adjoint. The exclusions for physical and local windows apply only to this error. The surviving site set therefore permits the summed local estimate.

With $h$ the side in fine units and $M_0=\lceil a^{-1/4}\rceil$, the deletion cost before polynomial losses is bounded by $\sqrt a\,h^{-2}\min(h^4,M_0)\le\sqrt a\,M_0^{1/2}$. On a cycle of length $s\ge2$, two inverse squares pay the smallest free box and the power is $s/2-(s-1)/4=(s+1)/4$. Thus the smallest path gain is $3/8$, leaving $1/4$ after losses. With only unpaired local slots the gain is at least $4/5$ before losses.

[Count (3)–(4)](overlap_local_ward_count_dec28.md) applies to unequal pairs with the other rays held fixed. Distinct anchors exclude equal middle ticks. The sum of inverse cubed distances over nonzero integer offsets is at most $2(1+\int_1^\infty x^{-3}\,dx)=3$. Averaging the obstructed fraction of middle steps gives the exceptional fine volume $C(1+y)^C a^{9/4}$ without a further factor $M_0$. The tree square budget yields $a^2(a^{-4}a^{9/4})^{1/2}=a^{9/8}$ before losses. Equal-anchor pairs cancel in color with their actual spin signs. This agrees with [Table §1](overlap_joint_schedule_table_dec26.md).

The joint square correction, scalar exponential and shared births stay unchanged. [The incidence rule (3)](overlap_breaking_multiple_contacts_dec28.md) acts on every unpaired site, including positive widths, with both shifts in a difference of the whole test. No ray interior is an incidence. The bounded measured comparison can therefore be used in [Limits §4](overlap_breaking_multiple_limits_dec28.md) at fixed resolutions. The constants need not be uniform along the diagonal. Separate limits of discarded contacts, full physical reconstruction and curvature comparison, a uniform remainder on all physical sources and both renormalized equations with arbitrary composite contacts require additional evidence under [map 1.35.0](../../milestones/ledger.json), blob **a153a8402ec12376b1d7a91bffa40a8e2e0154c2**. No spectral gap follows.

## 5. Independent finite checks

I computed exact kernel dimensions by integer elimination for all multisets of one through four signed rows on two bonds, including empty rows. I used identity conjugators and a second system of rational rotations constant within each class. All $2(9+45+165+495)=1428$ cases matched the product of invariant dimensions, including the free empty slots. Two equal single-bond rows gave dimension one. Reversing one sign gave zero before reorienting the paths.

For a separate check of the projection I integrated unit quaternions $g$ with probability Haar measure by exact sphere moments. I took $x$ to be the real part of $(1,2,2,4)g^{\pm1}(-2,3,6,0)/35$ in scalar-first quaternion coordinates. The polynomial $64x^6-80x^4+24x^2-1$ had squared norm one. Its pairings with all products of at most two adjoint entries of $g$ vanished in $2(1+9+45)=110$ tests. Its pairing with the cube of the first diagonal entry was $-316301238/12867859375$ for each orientation. These checks concern finite identities. The uniform conditional and continuum estimates use the arguments above.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
