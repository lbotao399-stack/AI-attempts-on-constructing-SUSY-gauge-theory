# The original Ward rows with every outgoing temporal link prescribed

Issue 149, Wilson–Majorana B08. Use the [unrestricted separated-cofactor theorem][subpole] on its even mesobox refinements, with all fine gauge links integrated, temporal antiperiodic gluinos and $\beta=4\log N/K$, $K>0$. Its one-loop coefficient in stiffness units is $b_{\rm pole}$. The temporal source separation is $t=N/3$. At any viable nonempty October ratio-three depth $L$, let $n=N/L$ be the outgoing side. Prescribe **all** $n^4$ positive temporal output links at arbitrary values. All other output links and all terminal fermions are integrated. Let $z\le C\beta$ be the effective last noise stiffness. The following bounds are uniform in the prescribed values.

* For every fixed $0\le b<77/100$, $-b/\beta\le m\le0$, the absolute original Ward row, divided by its observed signed vacuum, has upper logarithmic rate $-(b_{\rm pole}-b)/3$ at speed $N/\beta$, at **every** such depth. Either complete two-history fitting numerator or determinant, in its own pair of signed vacuum units, has twice this rate as an upper bound. In particular at $m=-12/(25\beta)$ the respective upper rates are strictly below $-7085704/10^7$ and $-14171408/10^7$.
* For any fixed $0\le b<b_{\rm pole}$ the identical conclusion holds when $n\ge\beta^2$ or $zn^2=o(\beta^2)$, and more generally under the one-history likelihood condition (3) below. This wider mass range includes the subpole theorem's original signed normalization. All assertions concern the real physical rows at the prescribed running masses.

**Reduction to the temporal holonomies.** The observed graph consists of $n^3$ disjoint oriented cycles of length $n$, with one time-zero root on each. For any original gauge-invariant fine polynomial coefficient, including its signed parts, its absolute value, or its oriented vacuum, the complete marked terminal law is gauge invariant. Indeed the original fine gauge transformations at the nested embedded sites induce all terminal site gauges in the tag-summed [October history][history]. With roots held fixed, solving successively along each temporal chain shows that two raw temporal assignments lie on the same orbit exactly when they have the same ordered cycle products. Product Haar measure on the raw temporal variables pushes to independent Haar measure on these products. The density therefore depends only on the ordered products. Continuity of the last noise density gives this representative at every assignment.

Given the preceding raw history and the genuine final frame and bond tags, the final noises on all temporal bonds are independent and central. Their products along disjoint cycles have densities $K_z^{*n}$ translated by the respective predicted products, where $K_z$ is the normalized one-link density proportional to $\exp(z\operatorname{tr}_{\mathbf2}(g)/2)$ and $*$ denotes Haar convolution. To see this, move each noise to the left through the preceding fixed predictions by conjugation. This preserves its law. Spatial final noises integrate to one. Thus the raw prescribed-field density for each invariant mark is its history integral multiplied inside by the product of these $n^3$ translated convolution densities. The tags remain shared in the predictions. Equivalently one may first push the raw observations to their products and then use the orbit identity above. Each history on a physical two-history product has its own independent gauge and tag variables. [Raw path and Haar reduction](conditional_terminal_cycle_review.md)

**Two bounds on a cycle.** For $z>0$ set $s_n=\exp[-n\operatorname{arsinh}(3/(2z))]$. The [single-bond Bessel estimate](terminal_cycle_sources.md) gives
$$
 \|K_z^{*n}-1\|_\infty\le D_n=\frac{1+s_n}{(1-s_n)^3}-1.
 \tag{1}
$$
At $z=0$ all cycle densities are exactly one. If $n\ge\beta^2$, then $s_n\le e^{-c n/\beta}$ eventually, uniformly at $z\le C\beta$. The product of the $n^3$ cycle densities differs from one by at most $C'n^3e^{-cn/\beta}$ for large $N$, since $n^3e^{-cn/\beta}$ is decreasing for $n\ge\beta^2$ eventually and its supremum there tends to zero.

There is also an all-length bound which is useful before mixing. For $Q\in SU(2)$ with class angle $0\le\vartheta\le\pi$, choose a Lie algebra element $X$ with $X^2=-I$ and $Q=e^{\vartheta X}$. Start with independent increments of density $K_z$, conditioned by their product being the identity, using the Haar product disintegration on $n-1$ free increments. The map on ordered increments $g_j\mapsto e^{-(j-1)\vartheta X/n}g_j e^{j\vartheta X/n}$ sends this bridge to product $Q$ and preserves its unweighted fiber Haar measure. Cyclicity moves both endpoint rotations of a single increment into $e^{\vartheta X/n}$. Under the weighted identity bridge, simultaneous conjugation leaves the joint law invariant. Therefore each $\operatorname{tr}(Xg_j)$ has zero mean. Each half trace of $g_j$ is at most one. Jensen applied to the exponential of the sum of these $n$ log-density changes gives
$$
 \frac{K_z^{*n}(Q)}{K_z^{*n}(I)}
 \ge \exp[-nz(1-\cos(\vartheta/n))]
 \ge \exp[-z\vartheta^2/(2n)].                                     \tag{2}
$$
The maximum is at $I$ by the nonnegative character multipliers $I_d(z)/I_1(z)$ and $|\chi_d(Q)|\le d$ in dimension $d$. Formula (2) also holds for $n=1$ by the direct one-bond expression. Let $a_n=(\min K_z^{*n})^{n^3}$ and $b_n=(\max K_z^{*n})^{n^3}$. Every observed product likelihood is between $a_n>0$ and $b_n$. Their log ratio obeys
$$
 \log(b_n/a_n)\le \tfrac12\pi^2zn^2,
 \qquad
 \log(b_n/a_n)\le n^3\log[(1+D_n)/(1-D_n)]\quad(D_n<1).
 \tag{3}
$$

**Positive observed physical division.** Write $Z$ for the unrestricted real signed vacuum and $Z_-$ for the mass of its negative part. On each strict strip $b<b_{\rm pole}$ the [signed chessboard theorem, (1)][chess] supplies $Z>0$ and $Z_-/Z\le C_b e^{-c_b\beta^2}$ eventually. For the vacuum $Z(T)$ at any raw prescription $T$, sign decomposition before division gives
$$
 Z(T)\ge a_n Z\big[1-(b_n/a_n-1)Z_-/Z\big].
$$
Thus $\log(b_n/a_n)=o(\beta^2)$ suffices for $Z(T)\ge a_n Z(1-o(1))>0$ throughout this entire strip. Conditions $n\ge\beta^2$ and $zn^2=o(\beta^2)$ each suffice by (3). For the observed original absolute row the upper numerator is $b_n$ times its unrestricted absolute numerator. The logarithmic cost after division is at most $o(\beta^2)+o(1)$, negligible at speed $N/\beta$.

For $n<\beta^2$ with arbitrary $zn^2$ use $b<77/100$. Then $L>N/\beta^2$, so the [physical angular comparison at full output](observed_terminal_forest_review.md) applies uniformly at real mass in the stated strip. After integrating the unobserved spatial outputs, it bounds $Z(T)$ below by a fixed positive multiple of the observed angular adaptive vacuum. The positive incoming angular measure is itself gauge invariant; its observed vacuum is at least $a_n$ times its unrestricted partition, and that partition divided by $Z$ tends to one. The upper comparison for each absolute row is still $b_n$ times its unrestricted absolute numerator. Now $\log(b_n/a_n)\le C\beta^5=o(N/\beta)$ by (3). Thus the unobserved subpole row exponent survives here as well. Together the two cases exhaust the depths for $b<77/100$. No site gauge transformations of deterministic fine temporal pins have been assumed: this subpole comparison integrates the fine gauge field.

**An actual sign criterion.** For one of the original fitting numerator and fitting determinant, let $F$ now be its difference of two ordered products on two independent histories at the same bare mass. This is the complete undivided scalar with all original clovers, spins and translated time slices. Write $B=\int F$ and $M=\int|F|$ in the original two-history positive gauge measure before Berezin division. In particular $M$ is the integral of the absolute *difference*, so real cancellations within a single pair are retained. The corresponding observed raw integrals are $B(T_1,T_2)=\int F W$ and $M(T_1,T_2)=\int|F|W$, with $a_n^2\le W\le b_n^2$ at separate arbitrary terminal prescriptions. Setting $c=(a_n^2+b_n^2)/2$ gives exactly
$$
 |B(T_1,T_2)/c-B|\le
 \frac{b_n^2-a_n^2}{b_n^2+a_n^2}\,M
 =\tanh(\log(b_n/a_n))\,M .                                       \tag{4}
$$
The same inequality with the two measures interchanged uses $1/W$ and the centered constant $(a_n^{-2}+b_n^{-2})/2$. Consequently **either** strict relative sign margin
$$
 |B|>\tanh(\log(b_n/a_n))\,M,
 \qquad\text{or}\qquad
 |B(T_1,T_2)|>\tanh(\log(b_n/a_n))\,M(T_1,T_2)
$$
implies identical nonzero signs of the observed and unrestricted fitted polynomial. In the mass ranges just proved the two normalizations $Z^2$ and $Z(T_1)Z(T_2)$ are strictly positive, so this is the sign of the corresponding physical normalized readout. For $n\ge\beta^2$ the threshold is bounded by $C n^3e^{-cn/\beta}$. Dividing numerator and absolute comparator by their own common signed vacuum leaves each relative-margin test unchanged. Neither margin has been evaluated on the full interacting integral.

On these long cycles one can also compare the normalized values directly. With $\delta=(1+D_n)^{2n^3}-1$ one has $|W-1|\le\delta$, so $|B(T_1,T_2)-B|\le\delta M$. Applying the same bound to the two-history vacuum gives $|Z(T_1)Z(T_2)/Z^2-1|\le\delta[(Z+2Z_-)/Z]^2$. If the last upper bound is $\xi<1$ then
$$
 \left|\frac{B(T_1,T_2)}{Z(T_1)Z(T_2)}-\frac B{Z^2}\right|
 \le\frac{\delta M+\xi |B|}{(1-\xi)Z^2}.
$$
The same calculation for a single signed row uses one cycle-graph likelihood and its own physical signed vacuum. Absolute-value majorization of its two independent ordered products supplies the doubled rate stated above; equation (4) tests their actual relative sign.

[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/subpole_winding.md
[chess]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[history]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L120-L134
