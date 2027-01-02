# Mixed changed-source regrouping on the original marked history

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), U03/U04 and U16, adjoint-overlap regulator. Input `45ce40323324dbb3897467e97e394b13cbe824d3`. Human operator Li Botao; OpenAI Dot, 2 January 2027. Scope: one physical step, after the exact mask/flag bijection, for a fixed finite order of changed input sources. No new ensemble, no positive mass gap, no score claim.

The original [Fixed marks (1)](overlap_order_marks_dec26.md) and [Jan 1 support correction §§2–4](overlap_anchor_flags_jan01.md) give a rooted sum and a single distinguished change. The following mixed coefficient version does not use a number-of-groups cap, nor charge a new hard flag for each occurrence of a changed source. It can be used for simultaneous contact/source changes in the corrected graph rather than applying separate single-change bounds with unrelated chosen histories. It is a quantitative local *receiver* of the original hit estimates, not a proof of those estimates.

## Mixed marked rooted-tree estimate

Fix one actual configuration, all old and enlarged supports, and their actual assigned flag sets. Index the recorded vertices after the exact reanchoring operation by \(v\), with enlarged support \(X_v\), cover \(n_v\ge1\), and \(|X_v|\le V n_v\), where \(V=(2b+1)^4\). The vertex lists keep the independent marked generators before the final linear substitution, as required by [Expansion §3](overlap_joint_construction_jan01.md#2-expansion). All forbidden products (repeated marks, inconsistent flags, and incompatible old supports) are discarded; for an upper bound it is legitimate to forget these restrictions *after* assigning the literal original price to a vertex. Activity majorants are nonnegative; signs and exact density identities remain on the original expression.

Let \(A_v(z)\) be the nonnegative polynomial majorant of the vertex, for independent square-zero change labels indexed by a fixed set \(I\), with coefficients \(a_{v,J}\ge0\). Evaluation at positive real \(z_i\) means ordinary polynomial evaluation of this representative, not substituting into an algebra with square-zero generators. Include all constituent orientation, frame and geometric prefactors, all literal source radii, and the exceptional-value norm in the coefficients. Write \(z_J=\prod_{i\in J}z_i\). With outgoing cover exponent \(a\ge0\) and spare cover \(d>0\), assume

\[
  \sup_x \sum_{v:x\in X_v} e^{(a+d)n_v} a_{v,J}\le B_J
  \quad(J\subseteq I),\qquad V\sum_{J\subseteq I}B_J r_J\le d
\]

for positive radii \(r_i\). The majorants are measured on the *same* protected physical step and same enlarged owner graph. If a vertex carries several changes together, its price is \(B_J\), not a product of independently assumed rarity factors. This permits mixed primitive derivatives or coincident hard-owner changes.

Fix a distinguished vertex \(v_0\) with an outgoing activity \(A_{v_0}\); include it exactly once. Let \(S_{v_0}\) denote the sum over connected recorded collections containing \(v_0\) of their activity products, with the actual union cover factor \(e^{a n(\cup X_v)}\). For connected collections concatenate the old covers, so \(n(\cup X_v)\le\sum_v n_v\). Then

\[
 [z_I] S_{v_0} \le \frac{e^{(a+d)n_{v_0}}A_{v_0}(r)}{r_I}.
\tag{1}
\]

**Proof.** Use the nonnegative ordered coefficient bound; choose for each distinct recorded connected collection a rooted spanning tree of its intersection graph, ordered by a fixed vertex ordering. Sum instead over all rooted trees with children unordered, allowing repeated vertices and conflicts. This majorant contains every genuine collection at least once: each collection's chosen tree has distinct child vertices and appears with exact coefficient one in the exponential formula (the factorial cancels all child orderings). For a finite rooted tree of height at most \(h\), write \(T_h(v)\) for the unrestricted tree generating sum, with weights \(w_v=e^{a n_v} A_v(r)\):

\[
 T_0(v)=w_v,\quad T_{h+1}(v)=w_v\exp(\sum_{u:X_u\cap X_v\ne\varnothing}T_h(u)).
\]

Repeated abstract tree occurrences in this positive majorant do not multiply a physical density term; in particular they must not be used to infer additional actual hard-event gains. Inductively \(T_h(v)\le e^{d n_v}w_v\): the exponent is bounded by \(\sum_{x\in X_v}\sum_{u:x\in X_u}e^{d n_u}w_u\le V n_v\sum_J B_J r_J\le d n_v\). Taking the increasing limit bounds the full positive sum. Every coefficient of the polynomial or series is nonnegative, hence extraction of \(I\) at positive radii costs at most \(r_I^{-1}\). This proves (1) without factors depending on the number of vertices, labels on distinct cells, period or total graph size. The distinguished root is excluded from the genuine vertex product whenever it would be repeated; allowing it in the majorant is harmless. For a hit at a specified site sum over all possible incident roots with the same weighted bound; multiple choices only enlarge the upper bound.

## Pure separated changes and mixed-owner limitation

In the special case where no primitive vertex carries more than one change, let \(B_\varnothing\le d/(2V)\) and \(k=|I|\ge1\). For \(B_{\{i\}}>0\), take \(r_i=d/(2kVB_{\{i\}})\). If the root itself is unchanged, (1) becomes

\[
 [z_I]S_{v_0}\le e^{(a+d)n_{v_0}}a_{v_0,\varnothing}(2kV/d)^k\prod_i B_{\{i\}}.
\tag{2}
\]

If a changed hit is identically absent its coefficient vanishes, which gives the zero case by monotonicity. For the general case with mixed primitive prices, one can choose arbitrary positive radii satisfying the premise of (1) and retain the individual joint prices. A mixed derivative at one owner with \(a_{v,\{1,2\}}>0\) but both singleton prices zero is an immediate obstruction to claiming (2) for arbitrary overlapping changes. In particular a rare flag shared by two marks is not two independent rare-event tests. The changed factors must be formed before any absolute value in the original signed coefficients, with the normalization and mask identity unchanged; this receiver never replaces the original signed difference by a different probability measure.

## Placement and repeated fixed-order use

At a common placement level one use of (1), with a prescribed portion of the incoming spare cover, handles all changes simultaneously, including mixed entries. It is not a new loss paid once per group. Local radii depend on the fixed *order of differences* but not the number of other groups. If several placements are actually performed sequentially, allocate separate reserves before the incoming step and restore the output cover by the ordinary stronger-cover estimate, as in the corrected Energy norm (11). One cannot iterate a loss of cover through all RG levels using this statement alone. Similarly, reanchoring and its old-coefficient derivative losses must already be absorbed in the displayed hit prices.

The finite replay is an independently enumerated subset/connectedness check of (1)–(2) and the mixed-primitive negative control, using rational weights and conservative rational bounds on exponentials. It is not a proof of the input hit prices, microscopic owner coverage, or the all-depth RG induction. The U03/U04 remaining condition is precisely the common actual regular/forced supplier of these hit prices and the ordinary stronger-cover transfer on the original interacting UV history; U16 likewise still requires actual A/P marker and winding source comparisons. No grade transition is justified by this packet alone.

Internal OpenAI Dot parent reviewer: independent replay passed; the positive rooted-tree bound checks under the same enlarged supports and cover assumption. It does not verify the microscopic provider. This is same-family AI review, not external referee or cross-model-family grade acceptance.

Replay command: `python3 -I -B check_mixed_changed_source_rooted_tree_jan02.py`. Observed output: `PASS: 120 exact rational connected-collection cases; mixed-owner negative control.`
