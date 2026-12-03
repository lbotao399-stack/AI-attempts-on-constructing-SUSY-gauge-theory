# Both signs of the full fixed-probe Ward integrand

Wilson–Majorana B08, [Issue 107][issue]. The [original probe][probe] is $\chi(0)$ and the spatially summed sink is at $t=N/3$ or $t\pm1$. Use $N=3t\ge36$, $\beta=4\log N$, $|m|\le1/2592$. In the [November marked normalization][su5] one retains the complete insertion inside the vacuum integral. Retain the fixed probe in each of its two independent histories. Translation invariance gives the same signed mean as independently averaging the origins. The absolute masses below refer to this fixed-probe representation.

Let $F=uP+v\widehat\delta$ be the real undivided two-history kernel of the numerator–denominator contrast with $u^2+v^2=1$. Let $M_+,M_-$ be the integrals of its positive and negative parts against the original two Wilson factors with product probability Haar. Both include the original oriented Majorana cofactors. At every admitted period,
$$
 |M_+-M_-|\le \tanh^2(16\beta)(M_++M_-),\qquad
 \min(M_+,M_-)\ge\frac{M_++M_-}{1+\cosh(32\beta)} .                    \tag{1}
$$
The 24 transformations below sharpen the upper bound on either orientation's odds at every admitted period to
$$
 \cosh(28\beta+\log 6)=3N^{112}+N^{-112}/12 .
$$
By the [absolute pressure bound](absolute_ward_contrast_pressure.md), both signs obey $\log M_\pm=-9N^4\log\beta+O(N^4)$, uniformly on the entire bare cap for large $N$.

## Four local changes of fundamental links

At the probe vertex choose two of the coordinate axes and negate the four incident fundamental links on those axes, keeping the gluino seam. All adjoint transports and their signed Berezin cofactors are identical. A plaquette through the vertex changes trace sign precisely when exactly one of its axes is chosen. There are four such planes with four leaves each. Every plaquette containing a changed link passes through the vertex. All distant sink clovers are untouched. Choosing complementary pairs of axes differs by a center gauge transformation at that vertex, which changes all eight incident links. Use the identity and the three choices $\{0,j\}$, $j=1,2,3$. Modulo that gauge transformation they form a group of order four. Every probe leaf is odd under exactly two of the four group elements, so its uniform orbit sum vanishes.

On a pair of histories write $F_{gh}$ for the kernel after applying respective elements $g,h$ of this group. Both unweighted row sums and column sums are zero because every term contains one probe leaf per history. The original sources, including the translated sinks in a centered difference, have exactly this property. Write $A_g,B_h$ for the corresponding one-history Wilson weights. Their maximum-to-minimum ratios are at most $e^{32\beta}$ since each of the sixteen changed defects varies by at most two. For $c_A=2A_{\min}A_{\max}/(A_{\min}+A_{\max})$ one has $|A_g-c_A|\le\tanh(16\beta)A_g$, and likewise for $B_h$. Subtracting both constants under the group sum gives
$$
 \left|\sum_{g,h\;\mathrm{center\ transformations}} A_g B_h F_{gh}\right|
 =
 \left|\sum_{g,h\;\mathrm{center\ transformations}}(A_g-c_A)(B_h-c_B)F_{gh}\right|
 \le \tanh^2(16\beta)
       \sum_{g,h\;\mathrm{center\ transformations}} A_g B_h |F_{gh}|.
$$
Integrate and divide by sixteen. Haar invariance gives (1). The actual equilibrium odds can be smaller than this bound and the favored orientation has yet to be determined.

## Exact elimination in the signed integral

For the sharper odds bound choose uniformly two distinct ordered axes and one of the two directions along the second. Flip both incident bonds on the first axis and that single bond on the second. The faces through the vertex correspond to pairs of radial bonds from different axes. The cut separating these three bonds from the other five has $3\cdot5-1=14$ actual faces, since one opposite pair crosses the cut. Each of the 24 leaves is changed with probability $14/24$ by symmetry. Thus the average $T$ of the 24 transformations satisfies $TF=-F/6$ with the other history fixed. Pointwise $F_+/6\le T F_-$ and $F_-/6\le TF_+$. Each transformation changes the Wilson exponent by at most $28\beta$. After integration the ratio of either one-history sign part to the other is at most $6e^{28\beta}$ in the undivided sense. The resulting signed function of the second history still has eigenvalue $-1/6$ under its own $T$. Applying the same bias bound there gives $|M_+-M_-|/(M_++M_-)\le\tanh^2((28\beta+\log6)/2)$ whenever the total mass is positive. Converting bias to odds proves the announced value.

In particular the [energy and spectral bounds (4)](absolute_ward_contrast_pressure.md) hold under each *orientation separately*. Conditioning the absolute contrast probability on either sign costs at most $1+3N^{112}+N^{-112}/12$. This polynomial is absorbed by its exponential energy margin. Thus both orientations exhibit the two kinetic and singular edge counts and their spectral sign halves, uniformly in the mass cap. They still enter the original signed integral with opposite signs.

Group the six planes at a vertex into the three pairs of complementary planes. In a fixed history let $H_j$ be the sum of the eight fundamental plaquette half-traces of pair $j$ in the chosen representative. Under the four transformations its multiplier is a sign $z_j$ with $z_1z_2z_3=1$. All four such triples occur once. The orbit Wilson tilt is proportional to $\exp(\beta\sum_{j\;\mathrm{plane\ pairs}}H_j z_j)$. The whole signed kernel is bilinear in the two independent triples of signs, since its probe in each history is linear in the original clover. In each history replace its probe contribution from pair $j$ by itself times
$$
 \mathbb E[z_j]=\frac{\tanh(\beta H_j)+\tanh(\beta H_k)\tanh(\beta H_l)}
 {1+\tanh(\beta H_1)\tanh(\beta H_2)\tanh(\beta H_3)},\qquad
 \{j,k,l\}=\{1,2,3\}.
$$
Expansion of the three exponentials on the four sign triples proves this formula. Pair the two resulting adjusted probes with the original propagators or saturated cofactors and restore both orbit-average Wilson weights. This computes the original signed conditional mean, including when one or more $H_j$ vanish. The remaining exterior integral determines the physical sign.

[Exact star, odds and conditional readout checks](check_fixed_probe_ward_center_signs.py). Human operator Li Botao. OpenAI Codex calculation. Distinct internal OpenAI Codex reviewer **transfer_review** checked the four-element calculation and derived the sharper 24-transformation odds bound. The signs in (1) are orientations of the complete real kernel. They may vary within a single Pfaffian sector.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[probe]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a66b7bac4860f046683220c4a23f2fb3bf5db2/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/sources/original_condition.md#L35-L52
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
