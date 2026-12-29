# A marked bond inside a common run

Use the data of [Comparison](README.md). The smooth one-tangent observation in [Transport §2](../../overlap_marked_transport_dec29.md) is used here with other separated differentiated paths. The additional step is to transfer the weak through derivative to a different bond **before** the replacements. This argument treats a derivative at a specified bond. In particular we cannot first replace the whole path by Haar and then differentiate a small total variation error.

## 1. Where to cut

Put $D_*=\lceil y^6\rceil$, $H=\lceil y^4\rceil$. Resolve the placements of the finitely many gauge averages of [Widths (1)](../../overlap_division_widths_dec25.md) and every path and scalar site of the coefficient. Use the **actual** coordinate runs of the common graph [Graph §1](../../overlap_microscopic_marks_graph_dec26.md), including the ticks of fixed polygons, subdivisions that are read, all smooth path factors, the stencil products at the placed widths and the individual links of any local gauge readings. Include actual reversals and repeats. One can break a circuit at a read boundary. No split is needed at a transverse crossing. For the local stencils of an unpaired direction the fixed physical gap to the active roots, when imposed, already excludes any mark in their neighborhoods.

At a root with one active bond $e$ call the choice exceptional if $e$ is within $100D_*$ along its periodic coordinate line of an end of **any** run on that line. This includes ends of other reads across which the marked run itself continues, and includes every short run. The condition uses just the positions. Here and below one may also declare the fixed local stencils exceptional along all their used bonds. Require distinct active roots at positive fixed physical gaps, and retained spectators with the buffers of [Equations §5](../equations.md).

Suppose $e$ is not exceptional and lies on a read. Orient the line in the positive direction. Write $D=D_*$. Choose disjoint intervals $A,C$ of length $D$, say the bonds numbered $-4D$ through $-3D-1$ and $3D$ through $4D-1$ from $e=0$. Use the letters also for their forward products and write $B$ for the intervening product. Reserve the bond $e'=-7D$. Every read of any of these bonds traverses the whole segment from $e'$ to the far end of $C$, forward or backward. A cut in the chart of a periodic line can be chosen outside this neighborhood. At multiple passages the whole product
$$
                             Z=A B C                                \tag{1}
$$
or its inverse is used each time, with the same $A,B,C$. Any previously specified derivatives at **other** roots act outside the segment. All windows from local physical coefficients and subsequently truncated equation kernels can be kept outside $A,C$ by the bounds below. A local measured link on the segment would have made $e$ exceptional.

## 2. Smooth hits and weak hits

Use a positive-link left tangent $\delta U_e=T U_e$ with a fixed traceless anti-Hermitian $T$. Resolve a variable two-link derivative into such components, keeping its transport in the multiplier. Let $B_-$ be the part of $B$ up to but excluding $e$. For a specified smooth hit the change in this traversal is
$$
             \delta Z=\operatorname{Ad}_{A B_-} T\, Z,\qquad
             \delta (Z^{-1})=-Z^{-1}\operatorname{Ad}_{A B_-} T.    \tag{2}
$$
For a representation use its differential, linear in the same Lie element. This covers a single specified occurrence, including a hit on a subproduct in a scalar contraction. Through the two stretches the resulting expression is a function of $Z$ and complementary data, **linear** in a single copy of $\operatorname{Ad}_A T_0$, where $T_0$ is independent of $A,C$. An undifferentiated neighboring occurrence still reads (1). Smooth derivatives at other, separated marks preserve this form.

For the weak derivative use one joint observation $Y$. First take a smooth function of its gauge arguments. Set
$$
    P=U_{e'+1}\cdots U_{e-1}=P_0 A B_-,\qquad
    V(U_{e'})=U_{e'}\operatorname{Ad}_P T .                           \tag{3}
$$
Vary **only** $e'$ by this vector field. The equality
$$
            U_{e'}(\operatorname{Ad}_P T)P U_e=U_{e'} P T U_e
$$
proves $VY=\mathcal X_e Y$ on every joint pullback in question. Inversion, repeated uses, products and the chain rule preserve it. It also holds with other link derivatives on $Y$ at the other roots. There is no equality asserted for a coefficient that reads only a proper subpath across $e$.

The field in (3) has Haar divergence zero since $P$ is independent of $U_{e'}$ and its components multiply fixed right tangents. Equivalently expand the fixed right tangents in left tangents at $e'$ and keep any divergence in [Equations (1)](../equations.md). Transfer this one derivative off $Y$ at $e'$. Transfer each remaining weak derivative off $Y$ at its own original bond. This uses (4) of Equations with every other coefficient inside the multiplier, including the previously transported generators. At the reserved root it creates local force or fermionic terms at $e'$, or differentiates an ordinary coefficient there. For example, a hit on another product at $e'$ uses its tangent **before** $A$, with the rest of that traversal still reading (1). The coefficient $\operatorname{Ad}_P T$ is untouched. Each term remains linear in $\operatorname{Ad}_A(\operatorname{Ad}_{B_-} T)$ with the additional outer $\operatorname{Ad}_{P_0}$ in (3). There are no derivatives at the other bonds of $P$. The shift by $7Da$ tends to zero, so the original conditional reduction for the physical reads is valid at $e'$ as well. If the original hit was smooth use (2) and transfer just the other weak derivatives. In either case all factors outside the long reads coming from truncated local data lie outside $A,C$.

We spell out the use with measurable functions. First do the fixed-cutoff integration with smooth functions on the finite product of graph groups. A measurable local link tensor that need not be smooth is a component of the **same** joint coefficient if it can be differentiated at an active bond. Retain its stencil among the reads. It is independent of $e,e'$ in the interior case. Approximation in the gauge arguments can use convolution on the finite products, or continuous tests followed by uniform smooth approximation. The transferred formula gives a finite measure, so equality tested against the smooth functions identifies the measures before testing by a bounded Borel function. Equivalently approximate in $L^1$ for the sum of the finite variation marginals in the transferred formulas. This step does not require convergence of a derivative of a Borel function under convolution. It gives no decomposition into independent transverse derivatives of a function on a graph with coincidences.

## 3. Actual marginal estimates

The absolute-cost argument of [Jets §1](../jets.md) applies after the transfers, including the fixed right tangent version at $e'$. The extra products in (3) have bounded norm, and their lengths and all multiplicities are polynomial in $M$. Use the truncation of [Integration §2](../../overlap_breaking_multiple_release_dec28.md) and [Force §2](../../overlap_equation_probes_dec27.md) at logarithm $-y^2$ and kernel length $O(y^2)$. For any prescribed power the discarded error is smaller than this power after the site sums. In a power of the finite-range contraction used for the overlap, bound the matrix entry of the power with its bounded number of derivative marks, without summing absolute values of individual walks. Thus a bounded number of radius $O(1+y^2)$ windows suffice. At each varied root at most one logarithmic force has to be truncated and different force windows are disjoint.

Use [Passage (1)](../../overlap_microscopic_marks_passage_dec26.md) at the lengths in [Source §2](../../overlap_coincident_marks_source_dec26.md). It applies to the original $T_{I,t}\,d\mu/\mathcal Z$ after exposing a bounded number of microscopic coordinates. For an output hit keep its first-step windows and all later data as in [Retained §5](../../overlap_joint_schedule_variation_dec26.md) and [Networks §4](../../overlap_measured_networks_dec27.md). Other retained physical multipliers can be applied at fixed $t$. The selected bonds lie in stretches of length $D_*$ after the allowed exclusions. The windows cost a bounded number of exclusions of radius $100H$. In fact the local windows at $e,e'$ themselves are far from the stretches. There is no separate reading of any recomputed chosen bond. For example the apparently extra read $P$ uses $A$ in full and does not read $C$. After passing to the smaller marginal all the dependence is through the variables displayed above. Apply Passage first to $C$, retaining $A$, then to $A$ on the **original remaining marginal**. Equivalently apply Passage to each one with all outside bonds retained and compose the two contractions. This gives product probability Haar on $A,C$ independent of the final outside marginal, up to $C_h M^{-h}$ in variation for every $h$. The error allowance includes all site choices, the transfer costs, fixed-degree products and the choice of an interior mark by positions.

For fixed $A,B$ integration over Haar $C$ gives exactly a Haar variable $Z$ independent of $A$. No other appearance of $C$ survives. The remaining average of $\operatorname{Ad}_A T_0$ is an invariant element of $\mathfrak{su}(2)$, hence zero. For instance conjugation by the three quaternion units fixes their own axes and reverses the other two. Their common fixed space is zero. Equivalently, fix a group element $g$ with $\operatorname{Ad}_g T_0=-T_0$ (a half-turn about a perpendicular axis, or the identity if $T_0=0$). The substitution $(A,C)\mapsto(Ag,B^{-1}g^{-1}B C)$ preserves (1) and product Haar and negates the integrand. This second form is the one in [MeasuredRuns](MeasuredRuns.lean). Thus the product-Haar term vanishes, separately at this resolution. This proves the bound
$$
    \sum_{\text{records with at least one interior hit}}
                    \|\nu_{\text{record}}\|_{\rm TV}\le C_h M^{-h} \tag{4}
$$
under the hypotheses in [Contacts §2](contacts.md). It concerns variation on the prescribed reads. It does not hold by treating a derivative of an unknown variation error as small, or by assigning independent new products to common occurrences.

Signed by OpenAI Codex GPT-6 under Li Botao, 29 December 2026 UTC.
