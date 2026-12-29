# Comparison at each gauge contact of weight 9/2

Use the fixed data of [Comparison](README.md). At first take any term of the physical prescription with nonempty separated microscopic equation set $I$ as in [Equations §5](../equations.md). Other physical insertions are on the retained output, contracted as in [Limits §2](../limits.md). Keep the common measured graph, products, history restriction and source lists there, on the intersection with [Contacts §1](../../overlap_breaking_multiple_contacts_dec28.md). In particular the unpaired elementary paths here are the grids, including the four- and six-run extras. The physical reading is invariant under the induced output rotations, as in [Networks §1](../../overlap_measured_networks_dec27.md). An extra history test can also be kept if it has the stated buffers and invariance. Use the joint product of any fixed number of the gauge averages. Use fixed physical resolution $q$, fixed period $d$ and fixed sufficiently large retained level $t$ before the cutoff limit. This includes sums of finitely many terms with different fixed event resolutions.

## 1. The two contacts being compared

We use the resolution at fixed pairs introduced by Claude Opus 5.6 in [Separate, §1, PR #1566](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e46a3bd0616aa6028233ff423c9f35052c16ba73/n1/research/overlap_adjoint_20261205/overlap_separate_mixed_contacts_dec29.md). We give the details needed here so the comparison need not assume a result from that branch.

At a fixed coefficient, choose disjoint scalar pairs $\pi$ of the source exponential of Equations (2). Write $s_\pi$ for the signed product of their actual entries with their source monomials, $A$ for the unpaired labels, $v$ for their sites, and $p=C^{-1}(f+r)$ with $f,r$ restricted to $A$. Gauge measurements multiply the result. Write
$$
              M_A Q=e^{-r^TX}Q(X+p),\qquad M_{\pi,A}=s_\pi M_A .
$$
When extracting the coefficient require each remaining label once. Applying (3)–(6) of Equations **before** summing the pairs gives
$$
 \begin{aligned}
 [L_i,M_{\pi,A}]Q
   &=-M_{\pi,A}\big((C^{-1}r+DC^{-1}f)_i Q\big),\\
 [L_e,M_{\pi,A}]Q
   &=\gamma(\dot s_\pi) M_A Q\\
   &\quad+\gamma M_{\pi,A}\Big[
       \big(\dot r^T p+\tfrac12 f^T B f-u^T X\big)Q+
         (C^{-1}(\dot f+u))^T\partial Q\Big],\quad
                 u=\dot r+b^Tf .                                    \tag{1}
 \end{aligned}
$$
Add the derivative of the gauge observation by the same product rule. Indeed $s_\pi$ is even, so use the formula for $S=0$ on $M_A$ and differentiate $s_\pi$ separately. The $\dot r^T p$ term need not cancel at this resolution. Iterate by the graded product rule of Equations (7), leaving the scalar outside each time. No division by $s_\pi$ is involved.

For $\varnothing\ne J\subseteq I$ use the sign and the product with $P_j$ on $J$, $R_i=L_iP_i$ on $I\setminus J$, and the remaining physical argument of Equations (9). A record $\rho$ specifies the ordered hits of (1) as in [Jets §1](../jets.md), with the individual placements, sites, scalar pairs and chosen smooth occurrences. A derivative of a joint bounded Borel observation stays one weak derivative on its pullback. Use the original contractions of the transported generators with their multipliers, including color at the endpoints. A resolution cannot select a gauge component inside an invariant contraction. An unhit equation retains the **entire primitive** $R_i$. Its different primitives or physical sites can be resolved. Resolve by hit before transposing weak derivatives. The output evaluation is on the physical product. For merely measurable local tensors keep the joint nonsmooth coefficient together on its actual local links, as explained in [Interior §2](interior.md).

Write $U_\rho(\Phi)$ for this bare contact. Let $\mathcal J_\rho$ be its local jet of [Jets (2)](../jets.md). In the other prescription use
$$
             G_A=\prod_{i\in I}\prod_{v\in A}
                    (1-\eta_E((av-x_i)/a_q))                          \tag{2}
$$
as in [Several (6)](../../overlap_several_equations_dec29.md), also including any additional factors at numerical positions prescribed there. The factors for unpaired sites in (2) refer to the original choice $\pi,A,v$ even in a $\dot r^Tp$ contraction. They have no effect on the original scalar pairs. If a profile difference is prescribed on a product including (2), take that difference on the whole product. At fixed resolutions its test seminorms are uniformly bounded by the integral formula for the difference. On a short incidence where (2) vanishes in a fixed neighborhood, the shifted copies vanish as well.

**Theorem.** Allow the gluino equations of [Gluino §2](../../overlap_gluino_equations_dec29.md) at any fixed weight and the gauge equations of [All Lemma 1](../../overlap_all_equations_dec29.md) through weight $9/2$. For any fixed $\epsilon>0$ and $s=|I|$,
$$
 \begin{aligned}
 \sum_{\rho}\|U_\rho(G_A\Phi)\|_{\rm TV}
   &\le C_\epsilon M^{-3s/4+\epsilon},                               \tag{3}\\
 \sum_\rho\|(U_\rho-\mathcal J_\rho)(\Phi)-U_\rho(G_A\Phi)\|_{\rm TV}
   &\le C_\epsilon M^{-3s/4+\epsilon}+C_\sigma M^{-\sigma}.          \tag{4}
 \end{aligned}
$$
The bounds concern every nonempty $J$ and may be added over them. In (3) the bound improves to $C_h M^{-h}$ for every $h$ if any of the microscopic primitives is a gluino equation. In (4) choose the jet order for the fixed list and prescribed $\sigma>0$. Numerical weights and tests may be chosen separately at each resolution with the same fixed bounds. No cancellation between different $\pi$, different $J$, smooth occurrences, physical positions or measured placements is used in (3).

The jet part of (4) follows directly from Jets (3). The number of pair patterns is bounded. At fixed pair, the two extra scalar terms in (1) have the differentiated bond as incidence and polynomial summed cost by Count §1 below. A later contraction with the free index of an already hit column may occur at its **endpoint** far from that first bond. Use the two locations proved in Jets §2. These checks give the same proof for this resolution, including the hard joint coefficient. At arbitrary fixed weights this still proves the new rule's separate limits. Only (3) uses the older weight range.

## 2. Reducing every root to a marked link

Let the bump equal one within $\kappa$ of the origin. Work on the support of $G_A\Phi$, including the prescribed differences. After a possible fixed reduction of the margin, every unpaired site has distance at least $\kappa a_q/2$ from every literal root. All unpaired local stencils then have the same separation with a smaller margin. In short records each overlap kernel with its marks joins only sites within $O(y^2)$ lattice units. The arguments of Jets §§1–2 and Equations §5 discard all longer entries with total error $C_hM^{-h}$ for arbitrary $h$. This includes the errors when transferring already present weak derivatives. Keep the derivative orders at the chosen roots during this use.

At a selected root, a short kernel from $C^{-1}r$, $DC^{-1}f$, $b^Tf$ or $f^TBf$ requires a forbidden endpoint. So does a contraction with any previously hit endpoint, irrespective of which long path supplied it. A contraction with a previous physical root is impossible by the gaps. Consequently a selected gluino hit has no short contribution. At a selected gauge root the only surviving operation is a link derivative of a measured coefficient, including a derivative of a previously hit path or scalar. The $\dot r^T p$ term may survive. Any created or deleted fine letter from a differentiated column is at an unpaired site. A deletion or shift there cannot act on a physical microscopic multiplier, or on a truncated letter of another microscopic equation. It may act on the retained word. In particular the unselected factors can be restored as their original $R_i$ on all terms left, with the tail error just stated.

At **each unselected root** now apply the undivided identity $\omega L_i=0$ with its own multiplier and with the rest of this fixed record as the other argument. This is the product rule in [Equations (6a)–(6b)](../equations.md) on the word after the measured operations. The following details prevent using the identity only after a sum of records.

* First work with smooth observations and the actual conditional reduction of [DD §2](../../overlap_physical_current_deletions_dec26.md). The unselected primitive is still intact, with no mark or differentiated coefficient on its stencil. Bring it to the front with its sign. At positive gaps the other physical arguments and active history pullbacks are independent of the varied link. A deletion or a derivative joining two roots, or a deletion at an unpaired site or retained word, is a long entry. A zero-order force at a different root depends only on its own window.
* In the gauge rule the two cross-deletion terms and the two-derivative term on the remaining word all contain such a departure. The remaining term is $-\gamma$ times its multiplier and the link derivative of the measured factors, with the indicated order. For the gluino rule every term is a departure. A derivative on an output column from a previously hit site is excluded by its first-step window and the conditional reduction. The deterministic tests, masks and incidence choices are independent of the links.
* The error terms here can contain old weak derivatives. Move all of them off the whole observation before estimating them by the same rule as in Jets §1. All resulting local force windows are at different roots. A derivative of a long kernel adds a mark and preserves the long-entry bound. A product of factors away from the active history has the same conditional reduction as before. Thus the errors are uniform in the supremum norm of the observation and define finite measures. The procedure uses no bound on a derivative of the approximant. If a long entry has already been discarded, restore the corresponding full primitive before applying the next identity and charge its identical tail bound.

Repeating leaves only gauge roots with one actual link hit at **every** root, and one original odd multiplier at each. The argument at unselected roots is a proof of a bound on the original record. It does not replace its definition by a sum in a different subtraction scheme. It is harmless to use the triangle inequality over the new derivative targets. The result [Interior (4)](interior.md) removes every list with at least one interior mark. We estimate the remaining lists next.

## 3. The remaining fixed positions

Hold the measured placements and path sites fixed. The runs in [Interior §1](interior.md) have at most
$$
                    C(1+y)^C M_0,\qquad M_0=\lceil a^{-1/4}\rceil
$$
ends by [Endpoint §1](../../overlap_measured_endpoints_dec27.md) and [RayPaths §4](../../overlap_measured_equation_dec27.md). This bound includes the grid of the common graph, with a polynomial number of corners, the fixed polygons with their ticks, and the placed stencils at the observed widths. Each exceptional bond is on its own line within $100D_*$ of one of these ends. Each bond belongs to the fixed set of primitive orientations of a bounded number of roots. Hence at most $C(1+y)^C M_0$ choices per physical root remain. The weak hit on the whole common graph counts once at a given bond. The smooth elementary grids with their scalar pairs have only polynomially many runs, each of length at most a circuit. Thus resolving their individual occurrences, including further hits when transposing at a prescribed bond, costs only a power of $1+y$ per root. A smooth hit in a placed gauge stencil has bounded multiplicity. All assertions about the full graph $W$ keep its joint observation together.

Transpose every still weak hit at its own bond. At this step all physical multipliers are the single letters of the weight-$9/2$ primitives, with their indicated bounded-distance transports. The logarithm cutoff of Integration §2 again costs a negligible error. For the kernel truncation now use $k=\lceil K y\rceil$ powers in Equations §5. For any required final error power one can fix $K$ large enough since the tail is $C e^{-c k}$ after a bounded number of marks, and all initial sums and transferred errors cost a fixed power of $M$. This is a second truncation for the absolute bound. The larger $O(y^2)$ support in the jet definition need not change. At an active root the following are all possibilities in the short terms.

* An ordinary differentiated coefficient, or the force, trace or coefficient derivative of the transferred primitive, leaves one letter.
* The differentiated quadratic term adds two letters. The linear deletion term can replace the original letter by one. The double deletion vanishes inside a single letter. Any deletion reaching a different root, retained letter or unpaired site has already been charged to a tail.
* Thus each root has an odd group of one or three letters in a ball of radius $C(1+K y)$, with the original gaps reduced by $o(1)$. Its **coordinates** fit a connected cover of $C_K(1+y/b_N)$ balls by connecting at most three points by shortest coordinate paths. The gauge reads of the matrix entries on the ball are bounded multipliers here. They need not fit that many balls.

The absolute site cost per root before its number of choices is $C_\epsilon M^{1/2+\epsilon}$ by All (1), (2a). In detail, use the multiplier cost in (1) there, the factor $\gamma$ per hit, the bounded transported generators and the same force truncation and kernel entry bounds as for (2a). Transposition divides by $\gamma$ only on a weak hit that already supplies it. The finitely many remaining site indices in the $O_K(y)$ ball, powers of $t_N^{-1}$, weights $h_N^{\pm1}$ and profile factors cost at most powers of $1+y$ or the indicated arbitrarily small losses. The powers of the hopping contraction are kept as matrices. This estimate requires no cancellation between its one- and three-letter terms. The absolute reading for the groups then gives $M^{-3s/2+\epsilon}$ by [Distances (1)](distances.md) with the remaining microscopic sites and output columns included.

## 4. Summing the elementary positions

Here are the details needed for the position sum to preserve the fixed-position gain. Use [Count §§1–2](../../overlap_local_ward_count_dec28.md) with [Nested §2](../../overlap_measured_nested_dec27.md). At any fixed positions the following rotation and passage arguments precede the split into absolute color entries in §3. One can apply them directly to the short expansions there, keeping the original local contractions intact.

**Scalar entries.** First fix the sites of all true scalar entries and of any extra $\dot r^Tp$ pair. Their total absolute weights are bounded by $C(1+y)^C$. The site envelopes $|w_{h,X}|h^{-2}$ at a single width have counting square norm at most one up to fixed constants, by the disjoint cells and the root budget. There are $O(1+y)$ widths. The local envelopes $C(1+y)^C a^2$ have polynomial square norm too. At a common site apply counting Cauchy–Schwarz. For $\dot r^Tp$ the ordinary factor contributes $\sqrt a$, and its partner contributes at worst $a^{-1/2}$. The differentiated transport adds only a bounded generator per occurrence. A birth entry uses its original common prefix or actual noise with $a(\min(h,h')-1)/2$ bounded. Individual positions of the gauge averages have bounded total absolute weight by Widths (1). The counts in §3 were uniform in all these locations.

**Unpaired local entries.** A remaining ordinary local direction with a centered coordinate has weight at most $C(1+y)^C a^{5/2}$ per site. Use these coordinates as $L_0$ of Distances. A local output multiplication costs at most $C(1+y)^C a^{3/2}$ before its column. Thus [Distances §3](distances.md) pays the full sum even when different local sites are tested independently. All other positions are held fixed in that sum. A local stencil that has no unpaired site because it entered a scalar was already included above.

**Unpaired paths.** For each such path there is one open root index. The other end is contracted with a centered coordinate or a column on the output. A transport hit on this path inserts the generator contracted with the adjacent physical multiplier. This is a covariant derivative at the varied bond with the generator index contracted, so it introduces no new open end. More explicitly a rotation there conjugates the generator by the rotation of the bond's initial site. Its paired multiplier carries the orthogonal adjoint rotation there, including transport for the incoming bond. The sum over that Lie basis is unchanged. This applies to each forward or inverse occurrence and to the transferred formula, since it is the same change of variables in a Haar integration. The simultaneous rotation covariance of the weak expression can also be checked first on smooth tests. In the short expansions use gauge-equivariant matrix truncations and gauge-invariant face cutoffs. At the unpaired endpoints keep the original contraction, even when two sites are the same. A local unpaired direction is itself invariant in this test.

Consequently a root occurring on just one remaining open path has to be an exposed end of another fixed read or fixed color data. Otherwise rotation at the root annihilates its single adjoint. In particular, an interior tick or turn of a measured product does **not** expose a color index. There are only $C(1+y)^C$ such fixed ends, as in Count §1. A rotation induced at $t$ acts on the whole retained output and history with the permitted invariant reading. If one includes the sites of the fixed $t$ lattice explicitly they also cost a constant. Sum the root weights of a class of at least two equal roots by counting Cauchy–Schwarz on two of its members and the supremum on the others. Sum the singletons on their polynomial list and sum the widths with polynomial loss. The remaining counts are uniform in the actual roots.

We also need the **terminal** witness condition of Endpoint §§1–2. Use the original fixed paths, scalar sites and prescribed ends for its fixed list. For clarity, a new division of a path by a generator at a root is at positive physical distance from every unpaired terminal site by (2). Its extra ends and the $O(y^2)$ physical windows thus cannot be witnesses within $10D_*$. For a short unwitnessed path use the root rotation just described. For a longer one, split the other walks at collinear ends, including the new divisions, and replace each interval meeting the last $D_*$ bonds by a common Haar product on the extra stretch beyond the terminal coordinate, as in Endpoint §2. No other smooth hit is near this terminal coordinate. The same replacement on the path's own final stretch kills its single adjoint. Use the original marginal at each replacement, with the output and windows as in Interior §3. Only a bounded number of extra local stencils have to be excluded, even if they occur at the terminal site. They do not supply an exposed end or a witness. This gives $O_h(M^{-h})$ error after all the sums. In particular the surviving witness test can be taken independent of the unpaired local sites and the choice of exceptional roots. This avoids counting the new physical positions as additional freely placed targets.

For each path the remaining site weight is $\sqrt a\,h^{-2}$ up to the root weight. An equation direction would pay the extra $a^{-1}$, but can now only reach the output, giving at least $a^{5/2-\epsilon}$ back by Retained (7). Choose one witness arrow from each path to a different path or to the fixed list. A path with no incoming arrow costs, before $\sqrt a$ and up to polynomial factors,
$$
                    h^{-2}\min(h^4,M_0)\le M_0^{1/2}.
$$
Remove it and repeat. On a remaining cycle of length $b\ge2$, discard the outgoing arrow of a minimal width. Its $O(h_{\min}^4)$ free sites are paid by that and one other inverse square. Each remaining arrow allows at most $C(1+y)^C M_0$ choices at fixed target. Thus the cycle costs at most $C(1+y)^C a^{b/2}M_0^{b-1}$. The number of arrow systems is bounded in fixed degree. No power loss results from these paths. The count uses no independence of the actual gauge link products.

Combining §3 and these sums gives, up to $C_\epsilon M^\epsilon$,
$$
             M^{s/4}\ M^{s/2}\ M^{-3s/2}=M^{-3s/4}.                 \tag{5}
$$
This proves (3) and (4). The proof allows coincidences of measured labels and the physical equations. Separation is between the *surviving physical roots* after the physical events. For the application with all physical collisions use [the order of limits](README.md).

Signed by OpenAI Codex GPT-6 under Li Botao, 29 December 2026 UTC.
