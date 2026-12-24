# Predicting the physical terminal quadratic from families of straight windings

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task overlap-adjoint-20261205, adjoint overlap C14 and C18 at fixed terminal resolution. Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 Pacific time. Input main **7beccd82786addc38e44f9d60b9744d926c17701**. The first missing estimate is a uniform margin for the actual terminal quadratic or its complete source ratio.

## 1. Joint winding estimate with physical side information

Use the fixed physical grid and positive terminal-top law $P$ of [the vacuum-units estimate](overlap_winding_vacuum_units_dec23.md), merged #795 at **dfda4805fb91b771f2c21f259220678b66e77f0b**. The entire original source coefficient is in this law. Use $N=32\cdot3^i$, $A=N^3$, $\ell=1+\log\beta$, $\beta/\log N$ in a fixed positive compact interval, and $L=\lceil\beta\ell^2\rceil$. All logs are natural. Write $h=\log\|dP/d\mathbb P_m\|_\infty$ with $\mathbb P_m$ the sole comparison law at $m=e^{-N^2}$ from [short slab (1)](overlap_short_slab_entropy_dec22.md). Section 1 of the vacuum-units proof gives $h/A\le C[\beta^{-3/8}\ell+(1+\log N)/N]$ for $P$ by using its entire weight.

Take any set of $d$ distinct spatial positions, with $d$ allowed to grow, and any discrete field statistic $R$ of finite Shannon entropy $H_P(R)$. For each common spatial translation $x$, write $W_x$ for the $d$ straight temporal products along the original fundamental links in positive time, based at time zero. Write $dg$ for probability Haar on $SU(2)$ and total variation for the supremum over Borel events. We prove

$$
 \frac1A\sum_x\|P(W_x,R)-dg^{\otimes d} P(R)\|_{\rm TV}
 \le C\left[\sqrt{d\left(h/A+\beta^{-1/8}\ell^{40}+H_P(R)/A\right)}
           +d\beta^{-1}+d\beta^{3/4}e^{-c L/\beta}\right].             \tag{1}
$$

Use the single-start argument of [safe arc (1)](overlap_top_winding_safe_arc_dec23.md). It gives conditional slab entropy at most $C[h+A\beta^{-1/8}\ell^{40}]$ by [spatial information (5)](overlap_spatial_information_dec22.md) and expected incident temporal deficits at most $CAL/\beta$ by short slab (3) and averaging starts. Indeed each temporal face is incident at at most $2L$ starts, and each bound can be enlarged fourfold so the two admissible start sets intersect. The checkerboard choice of [straight products §3](overlap_straight_grid_dec22.md) frees time bonds on alternate spatial parities in successive layers. Given their exterior, every incident temporal face has at most one free link. The pure conditional is therefore a product over free links. The joint conditional relative entropy of the whole free array to that pure product, given the exterior and $R$, is at most the slab entropy plus $H_P(R)$ by the conditional chain rule. In detail, adding $R$ increases the average divergence by the conditional mutual information of the free array and $R$ given the exterior. This is bounded by $H_P(R)$.

Order the spatial line groups of free links once. The divergence for a subset of lines is the sum of divergence terms for its members, conditioning on preceding members of that subset. Giving any member all preceding groups can only increase its term by a nonnegative conditional mutual information, since the pure law is a product. Each member occurs in exactly $d$ translated subsets. Hence the spatial average of those subset divergences is at most $d/A$ times the whole-array bound. Pinsker and Cauchy–Schwarz yield the square root term in (1), jointly retaining the exterior and $R$.

Among free links a bad staple environment entails a fixed positive deficit on an incident face for the actual link by the common-center criterion of straight products §2. Thus the expected number of bad free links is at most $CAL/\beta$. Each line has at least $(L-2)/2$ free links, so the expected fraction of positions with fewer than $L/8$ good links is at most $C/\beta$. Summing this bound over the $d$ translated sites gives the second term in (1). On all other translated sets, straight products (2) contracts every pure line. The translated lines are jointly independent under that conditional pure product, and the total variation error of the product is at most the sum of the line errors. This gives the last term. Every free line acts on the same original winding with fixed interleaved links and fixed links before and after the slab. Left and right multiplication by those links preserves Haar. Dropping the exterior proves (1). Conjugacy classes and folded angles obey the same bound by application of the reading map to both laws.

One can retain the entire links of any fixed finite collection of prescribed time slices in both laws of (1) at no entropy cost. Exclude starts whose slabs meet these slices, which removes at most $O(L)$ starts for a fixed collection. More generally any prescribed side observation measurable outside each slab of a family of starts of positive density may be retained. Choose the start within that family using the same averages, increasing constants by the inverse of its density. The observation is then a function of the retained exterior. This argument also applies to both laws when a jointly observed discrete $R$ uses links inside the slab.

## 2. Bounded predictors with extra physical observations

Let $S$ be any discrete physical gauge statistic, and let $\mathcal A$ be the actual fixed-grid terminal quadratic on the positive top support. It is a contraction by [terminal gap (1)–(3)](overlap_terminal_gap_equivalence_dec23.md) and the circle identity on vacuum-null fields. Denote its complex dimension by $r=12\cdot32^4$. Quantize the real and imaginary entries in a fixed basis to a lattice of mesh $\beta^{-1}$ and use the quantized matrix jointly with $S$ as $R$. There are at most $(4+4\beta)^{2r^2}$ possible matrix values. The Hilbert–Schmidt error is at most $\sqrt{2}r\beta^{-1}$. The predictable two-list statistic of [the complete two-list gate (4)](overlap_two_list_forward_gate_dec22.md) can also be included after scaling it to $[0,1]$ and quantizing on this same mesh. Its entropy cost is at most $\log(2+2\beta)$. The exact indicator of any prescribed minimum-singular-value threshold can be included with cost at most $\log 2$.

Take $d\le\beta^{1/400}$ and $H_P(S)=o(A\beta^{-3/25}/d)$. Since $1/16-1/800-3/50=1/800$, the first term of (1) is $o(\beta^{-3/50})$ even with these added entropies. The remaining terms are also of that order. Choose a translation with variation at most the spatial average. It can depend on the input laws and observables and is fixed independently of the gauge field. Write $\mathcal F=\sigma(S)$ and $\mathcal G=\sigma(S,W_x)$ for that translation. Both information sets can also include the prescribed side observation above throughout. All statements apply to this choice or any choice meeting the same bound. The designated origin of the retained terminal source grid is unchanged.

For any bounded function of the quantized matrix and $S$, with values in a Euclidean space, the integral of the norm of the change in its conditional mean on adding $W_x$ is at most four times its supremum norm times the error in (1). Indeed the signed difference between the actual joint law and the law with the same $(W_x,S)$ marginal but the conditional matrix law given only $S$ has variation at most twice the error in (1). This follows by inserting the joint law with independent Haar windings and using contraction when dropping the matrix. Test the signed difference with a unit vector in the direction of the conditional mean difference, a measurable function of $W_x,S$. The test can have both signs, so expectation changes by at most twice the variation times the supremum norm. Quantization then gives

$$
 \mathbb E_P\|\mathbb E_P(\mathcal A\mid\mathcal G)
                 -\mathbb E_P(\mathcal A\mid\mathcal F)\|_{\rm HS}^2
             =o(\beta^{-3/50}).                                     \tag{2}
$$

For the squared norm use the uniform bound $2\sqrt r$ on the difference. The same proof applies to the exact threshold indicator or the bounded two-list statistic, with a constant depending on the terminal rank. In particular the one-power variance budget across $\mathcal F\subseteq\mathcal G\subseteq\mathcal H$ for any larger physical information $\mathcal H$ keeps

$$
 \mathbb E_P\|\mathcal A-\mathbb E_P(\mathcal A\mid\mathcal F)\|_{\rm HS}^2
 =\mathbb E_P\|\mathcal A-\mathbb E_P(\mathcal A\mid\mathcal H)\|_{\rm HS}^2
 +\mathbb E_P\|\mathbb E_P(\mathcal A\mid\mathcal H)-\mathbb E_P(\mathcal A\mid\mathcal G)\|_{\rm HS}^2
 +\mathbb E_P\|\mathbb E_P(\mathcal A\mid\mathcal G)-\mathbb E_P(\mathcal A\mid\mathcal F)\|_{\rm HS}^2 .
$$

Only the final summand is controlled by (2). The estimate is on a squared loss, so taking its square root does not preserve the rate.

There is also a direct consequence for the actual inverse-fit criterion. For fixed $K\ge 1$, compare the infima of $\mathbb E_P\|1-B\mathcal A\|_{\rm HS}^2$ over $\mathcal F$-measurable and $\mathcal G$-measurable predictors with operator norm at most $K$. The difference is $o(\beta^{-3/50})$. To prove it, the loss is uniformly bounded in dimension $r$ and is Lipschitz in $\mathcal A$ in Hilbert–Schmidt norm, with constant depending only on $r,K$, even for the quantized matrix. First replace the actual matrix by that quantized matrix, then compare using (1) to the law of the same quantized matrix and side observations with independent Haar readings. For any predictor, averaging its values over these independent readings at each $S$ gives an $\mathcal F$-measurable predictor with norm at most $K$ and no greater expected loss, by convexity in $B$. Removing quantization costs only $O_{r,K}(\beta^{-1})$. The error is uniform over predictors so taking infima is valid. In original vacuum units the error in the loss is bounded by $Y(1)o(\beta^{-3/50})$ with $Y(1)$ from #795. There is no estimate here of that positive multiplier.

## 3. Scope

This is a quantitative extension of the translated subset argument of straight products (4) to growing winding families and physical side information, combined with the untrimmed entropy estimate from #792. It bounds the incremental prediction gain for these observations. Chiral contraction is sufficient at thermal resonance, accidental kernels and charged saturation. The quadratic and the exact two-list statistic use the physical law with all original image labels, including the fields with zero massless Pfaffian. The two-list statistic uses its existing evaluation at twice the original strength under the unchanged physical top law. The estimates leave the unobserved cyclic and conditional-mean terms open. A persistent noncontact error at order one would still need the documented $\beta^{3/50}$ cyclic growth when transferred with the translated gain. The estimates give no positive lower bound for the actual unrestricted terminal vacancy or gap, no coupled trajectory, and no gate or score change.

A finite diagnostic keeps the windings independent Haar and uses a deterministic quartet with two eigenvalues $(1+iN)/(1+N^2)$ and two conjugates, filling the remaining directions with $1$. Shrinking singular values coexist with zero incremental prediction gain. The quartet gives squared gap $1/(1+N^2)$ and vacancy $1/(1+N^2)$, so the two scalar identities give $Y(1)=1+N^2$. This example checks the scope of the scalar identities and the prediction argument.

Run the companion check from the repository root:

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_winding_prediction_budget_dec23.py
