# Joint path widths and Borel local rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Lean entry](SeaWidths/Application.lean) · [Replay](REPLAY.md) · [Parent](../overlap_d01_measured_path_geometry_20261230/README.md)

Construction, adjoint overlap, D01.2. Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra on 30 December 2026. Import `SeaWidths.Application` and open `XuGap.SeaWidths`.

[Paths §1](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) adds different measured widths and a local part before it takes variation. Here a root can recur across any number of widths, each with a different cost. The local row and the other end of the cut can be Borel functions of the same gauge field.

## Measured family

Work at one positive residual stage with $0<a\le1$ and $na\le d$. All prices $P_m$ below denote [budget](../overlap_d01_projected_sea_rows_20261230/SeaRows/SameSea.lean), including the integration and the physical vacuum divisor. Retain the parent's finite route and spin data. The path sum is $F=\sum_i z_i X_i$, where $X_i$ is a packet with root and open color $k_i$. Assume the following [input](SeaWidths/Collection.lean).

* The squared outer coefficients sum to at most $Wa$. For each packet the squared inner coefficients sum to at most one.
* In packet $i$ a site is the endpoint of at most $B_i$ paths. Each lift obeys the parent's monotonicity and span restrictions.
* The signed near and traversal bounds hold at color zero for each packet, with $r_i\ge4$, $P_i\ge0$ and depth $\lceil a^{-1/20}\rceil$. They are precisely [PerPair](../overlap_d01_measured_path_geometry_20261230/SeaGeometry/Cutoff.lean). There is no cross-width estimate in this input.

Set
$$
 q_i=B_iP_i\big((4r_i+1)^4+d^4\big),\qquad
 \sum_{i:k_i=k}q_i\le Q_* \quad\text{for every occurring } k.
$$
Take $Q_*\ge0$. [Joint price](SeaWidths/Envelope.lean) gives $P_m(F)\le WQ_*a^{4/5}$. It requires no bound on how many widths share an output slot.

For the estimate on each draw, let $L$ bound the number of individual terms at an endpoint and spin. Let $f$ be one Borel row with $\|f\|\le Z\sqrt a$ on active configurations and $P_m(f)\le D a$, $D\ge0$. This last estimate is the input from [Local (2)](../mass_gap_d01_vanishing_sea_mass_20261229/local.md). The [ordinary row theorem](SeaWidths/Rate.lean) gives

$$
 \|F+f\|\le(\sqrt{LW}+Z)\sqrt a,\qquad
 P_m(F+f)\le\big(\sqrt{WQ_*}+\sqrt D\big)^2 a^{4/5}.
$$

The first inequality holds on the active set. For a local bound on all configurations the same triangle inequality uses [on_draw](SeaWidths/Slots.lean) there. All constants may depend on the cutoff.

A [tag](SeaWidths/Tags.lean) can include the path type as well as the width. Suppose there are $J$ available tags, each with distinct root-color keys and distinct endpoint-spin slots internally. Then $L=J$ and $Q_*=JQ$ work for $q_i\le Q$. [paths_with_local](SeaWidths/Application.lean) takes that version directly with the local cost expressed as $-\Re\operatorname{physical}(f,f)$ through the actual ordered partner. No chirality restriction is needed for this partner. For a chiral input the spin mate gives the equivalent signed price through [read_price](../overlap_d01_projected_sea_rows_20261230/SeaRows/Reading.lean).

## Why the row sum occurs

The [exact identity](SeaWidths/Group.lean) groups terms by site and open color. Independent gauge rotations remove cross terms **between** groups. Terms within each group still add coherently. If $P_m(X_i)\le p_i^2$, $p_i\ge0$, the [signed pairing and its Hermitian part](SeaWidths/Cross.lean) give

$$
 P_m(F)\le \sum_k\left(\sum_{i:k_i=k}|z_i|p_i\right)^2
 \le C\sum_i|z_i|^2 .
$$

The second inequality for every weight vector is [equivalent](SeaWidths/Criterion.lean) to $\sum_{i:k_i=k}p_i^2\le C$ at every occurring label. In a nonempty family the maximum of these sums is attained in the scalar estimate by choosing weights proportional to the profile on that group. This optimality concerns the scalar estimate only. A gauge-field packet need not attain the first inequality. [Finite prices](SeaWidths/Collection.lean) keep the original near and far contributions separately before the spacing is restored.

## Integrability and variation

An active configuration has positive sea mass and satisfies the gauge admission conditions of the finite stage. [Controlled](SeaWidths/Bounded.lean) requires measurability and a norm bound on the active set. Off that set the sea density vanishes. For fixed rows one can use the parent's continuity for the ordered signed density and lower semicontinuity for the absolute variation. For fixed fields both quantities are continuous in the row pair. A [joint measurability argument](SeaWidths/Measurable.lean) therefore covers Borel rows, including collisions of heights. The [integrable majorants](SeaWidths/Dominated.lean) use the original positive sea and a finite constant. This part uses $m>0$ at each cutoff and requires no uniform lower bound on $m$.

For a second bounded Borel row $w$ let $V$ denote the original [whole-height variation](../overlap_d01_projected_sea_rows_20261230/SeaRows/Reading.lean). With $u=F+f$ the [two-slot estimate](SeaWidths/Borel.lean) gives

$$
 mV(u,w)^2 \le P_m(u) [\|w\|^2]_m .
$$

[absolute_event](SeaWidths/Application.lean) permits an additional real Borel weight of absolute value at most $M$ on active configurations, multiplying the sum of absolute values. When $\|w\|\le H$ the resulting absolute integral after division by the same vacuum is at most $MH\sqrt{P_m(u)/m}$. The signed estimate has already been taken at this point. Inserting a spectator into its hypothesis could destroy the cancellation.

## Remaining work

The input to this theorem still includes the actual choice of widths and their deterministic weights, the [signed Links estimates](../mass_gap_d01_vanishing_sea_mass_20261229/links.md), the integrated local price and bounds on the constants along the physical sequence. General complex weights depending on the height, incident contacts, higher matchings and a strict zero-sea limit require further arguments. This package makes no change to any score.
