# Removing two temporal sheet couplings in the physical Ward integral

Issue 149, cliff40-15, Wilson–Majorana B08.3. Input `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. Li Botao, human operator. OpenAI Codex, derivation. Use the spatially averaged source and summed sink of the [parallel-plane reduction](parallel_sheet_ward.md). A sheet consists of the $N_s^2$ temporal plaquettes of one spatial direction at fixed longitudinal coordinate and fixed time. The time circle has $n$ slices. Use the original Wilson stiffness $\beta$ and thermal spin seam.

## Deleting the two marked sheets

On one plane orbit, let $p_{ab}$ be the conditional probability that the two distinct marked increments have signs $a,b\in\{1,-1\}$. The fields at the other times contribute the same positive weight to $(a,b)$ and $(-a,-b)$ after removing these two couplings: the product constraint only sees $ab$. Thus $p_{ab}=C_{ab}e^{aJ_u+bJ_v}$ with $C_{ab}=C_{-a,-b}$, including the common normalization. The exact two-sign determinant gives
$$
\begin{aligned}
 |\operatorname{Cov}(y_u,y_v)|
 &=4|p_{++}p_{--}-p_{+-}p_{-+}|\\
 &\le 2(\sqrt{p_{++}p_{--}}+\sqrt{p_{+-}p_{-+}})\\
 &=\mathbb E_{\rm orbit}\exp(-J_u y_u-J_v y_v).
\end{aligned}                                                        \tag{1}
$$
Indeed either square root is at most $1/2$ by the arithmetic–geometric mean inequality. The same bound holds on an arc with either fixed endpoint parity. The right side is the conditional ratio for setting the two sheet couplings to zero. The actual multiplier is the exponential of minus $\beta$ times the sum of the half-traces on those sheets.

In the [original temporal transfer, equations (2)–(4)][transfer], convolution on one such plaquette changes from the Wilson kernel $e^{\beta\operatorname{tr}U/2}$ to the constant one. The latter is the Haar projector. Relative to the former its sole nonzero eigenvalue is $\beta/[2I_1(\beta)]$, where $I_1$ is the order-one modified Bessel function. Projection onto the physical space commutes with each central convolution. Tensor the relative factors within their own time layer and apply Schatten Hölder between layers, with the original Fock multipliers on either side. The absolute value of the signed vacuum ratio for deleting $k$ distinct temporal plaquettes is at most
$$
 \left(\frac{\beta}{2I_1(\beta)}\right)^k .                           \tag{2}
$$
This applies to the two sheets with $k=2N_s^2$, including at signed bare mass. The positive scalar multiplying the original Boltzmann kernel is identical in the two integrals.

Let $\Delta G_{\sigma,EE}(v)$ be the true vacuum-normalized electric entry minus the entry formed by multiplying the two one-leaf conditional means. For $m>0$ on the physical cap and $v=t,t\pm1$, $t=N/3$, $n=N_s=N\ge18$,
$$
 |\Delta G_{\sigma,EE}(v)|
 \le \frac{24}{m}(1+m)^{-v}
      \left(\frac{\beta}{2I_1(\beta)}\right)^{2N^2}.                  \tag{3}
$$
For each ordered pair of leaf choices only the common direction and longitudinal sheet can contribute. The absolute value of the undivided cofactor contracted with its two representative leaf profiles is invariant under the sheet flips: each profile picks up just its one common sign. A sheet-restricted source and sink have norm product at most $1/(4N_s)$. Apply (1) against this invariant absolute cofactor. At positive mass the [physical sheet inverse](two_endpoint_slabs.md) costs $m^{-1}(1+m)^{-v}$ times the profile norm product. The multiplicity is $3\cdot16\cdot 2\cdot N_s$ from the directions, ordered leaf pairs, spin rank and longitudinal positions. The average over time origins has mass one. The vacuum bound (2) proves (3). The magnetic and mixed entries are already exact under the replacement.

## Uniform signed interval and physical current scale

For $-12/(25\beta)\le m\le0$, $\beta=4\log N/K$ with fixed $K>0$, the corresponding bound is
$$
 |\Delta G_{\sigma,EE}(v)|\le C\beta e^{-cv/\beta}
      \left(\frac{\beta}{2I_1(\beta)}\right)^{2N^2}                  \tag{4}
$$
for fixed $c>0$ sufficiently small and all sufficiently large compatible physical periods. After (1) freeze all temporal links, both spatial slices incident to each deleted sheet, and all spatial slices of the source and sink clovers. Their number is bounded independently of $N$. The multiplier is now fixed and nonnegative, and the two unit sheet profiles including their clover coefficients are fixed. The [fiber estimate for separated insertions](conditional_angular_forest.md) bounds the absolute cofactor integral on every such fiber by $C\beta e^{-cv/\beta}$ times its **original signed vacuum integral** and the profile norm product. This fiber vacuum is positive. Integrating with the fixed deletion multiplier gives exactly the signed vacuum with those two sheet couplings removed. Apply (2). No division by an individual Pfaffian occurs.

For completeness, on $0\le m\le1/2592$ the prefactor in (3) may instead be replaced by $24 e^6 V$, uniformly down to zero, where $V=N^4$. Set $\epsilon=1/V$. Since $\operatorname{Re}D_m\ge0$,
$$
 D_{m+\epsilon}^*D_{m+\epsilon}
 =D_m^*D_m+2\epsilon\operatorname{Re}D_m+\epsilon^2 I.
$$
The comass of the original undivided two-row cofactor is the product of the largest $6V-1$ paired singular amplitudes. By the minimum principle it is bounded by $\operatorname{Pf}_{m+\epsilon}/\epsilon$ in the original orientation. This also holds at a zero of $\operatorname{Pf}_m$. In the [canonical complementary occupation basis][occupation] the mass increment multiplies the middle Fock density by relative eigenvalues in $[1,(1+\epsilon)^{6N^3}]$ on each spatial slice. Congruence with the fixed shears and electric half-kernel, followed by the eigenvalue minimum principle in the thermal trace, gives $Z_{m+\epsilon}/Z_m\le(1+\epsilon)^{6V}\le e^6$. Use (2) at $m+\epsilon$ before comparing the original vacua. The positive transfer argument for (2) requires $m+\epsilon>-1$.

Let $\lambda$ be the smaller least eigenvalue of the two physical spin Grams at $t=N/3$. The [fixed-band lower bound](../reviews/full_current_fixed_band_scope.md) gives $\lambda\ge c g^2 A^{-N}$ for fixed $A>1$ throughout the mass cap. The two complete spin columns have bounded two-order norms there. Replacing the electric entries in either original two-history product changes it by at most a constant times the largest one-entry error and its square, in vacuum units. This follows by expanding the two products of entries at $t,t\pm1$ in [the original spin identities](positive_mass_spin_order.md#original-two-spin-algebra). Since $2I_1(\beta)/\beta$ is the Haar integral of $e^{\beta\operatorname{tr}U/2}$, its logarithm divided by $\beta$ tends to one: restrict the lower integral to any fixed Haar cap with half-trace at least $1-\eta$, then let $\eta\downarrow0$. On the entire interval $[-12/(25\beta),1/2592]$ intersected with the physical cap, uniformly,
$$
 \limsup_{N\to\infty}\frac1{\beta N^2}
 \log\frac{|\Delta P|+|\Delta\widehat\delta|}{Z_N^2\lambda^2}\le-2 .   \tag{5}
$$
A zero error has logarithm $-\infty$. The remaining sign test concerns the product-of-conditional-means entries integrated over the true gauge orbits.

## A single choice of the sheet increments for an October observation

At a fixed representative choose, independently on each plane, the parity-allowed increment sequence maximizing $\sum_u J_u y_u$. Without zeros it is $\operatorname{sgn}J_u$ if this sequence has even parity. For odd parity change the sign at a smallest $|J_u|$. A fixed tie rule and a measurable choice of representative suffice. Retain the uniform initial plane signs. Couple the original and maximizing fields using the same initial signs. If the sampled sequence differs from its maximizer on one plane, their disagreement set has even positive size. The sum of the actual $J_u y_u$ over this set is nonpositive by optimality. Partition the set into pairs. At least one pair has nonpositive sum, including in the case of a tie. Its indicator is at most $\exp(-J_u y_u-J_v y_v)$. A union over $3N_s\binom n2$ possible pairs therefore pays the **two-sheet** price (2).

For a bounded terminal observation use its actual pullback under the normalized October history, keeping the shared frame tags. If the two fine fields agree their conditional expectations are equal. Otherwise the difference is at most twice the observation's supremum. The same comparison holds when the observation multiplies a complete original clover row. Taking the invariant cofactor comass first costs a fixed constant times the original spatial source/sink norm product, bounded for a spatial average and summed sink. For a fixed point source it costs at most a further $N^{3/2}$. For $-12/(25\beta)\le m\le0$ the [conditional vacuum and comass bounds](conditional_angular_forest.md) apply to the four fixed spatial slices of each candidate pair. At $m\ge0$ use the preceding global lift for a cofactor and vacuum positivity for a gauge mark. The polynomial pair count preserves upper error rate $-2$ at speed $\beta N^2$ in original vacuum units.

One may also **restrict the measure** to the chosen maximizing increments. The absolute integral on the excluded configurations satisfies the same bound by the pair union, for both the unmarked vacuum and the full rows. The restricted signed vacuum divided by $Z_N$ tends to one. Its ratio with a restricted numerator therefore retains the same upper error rate after normalization, since the full normalized absolute rows grow at most polynomially. On each quotient orbit the restricted unnormalized sum is exactly $2^{3N_s}\exp(\sum_{i,k}\max_y\sum_u J_u y_u)$ times the common unchanged weight, with the original orbit Haar divisor; $i,k$ enumerate planes and each maximum uses its own parity constraint. Integrate the residual initial signs for a center-sensitive observable. In the unmarked two-history Ward products dividing by $Z_N^2\lambda^2$ preserves the rate $-2$. A conditioned terminal observation needs its own normalizing mass.

[Lean proof for the normalized October transition](../OctoberSheetDeletion.lean) · [Two-build receipt](../sheet_deletion_receipt.json) · [Exact two-sheet calculation](check_two_sheet_price.py) · [Independent scope review](../reviews/two_sheet_price_scope.md)

[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
[occupation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/rare_spatial_boxes_negative_gap.md
