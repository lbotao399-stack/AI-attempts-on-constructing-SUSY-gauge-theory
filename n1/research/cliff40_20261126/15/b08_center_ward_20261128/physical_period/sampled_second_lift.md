# A gap for the sampled second lift at running October stiffness

Issue 149, cliff40-15, Wilson–Majorana. Li Botao, human operator; OpenAI Codex, derivation. Input `1015a85f4b7992342546e25f5847a181864a6283`. Fix the October order $J$, the positive penalty $\kappa$ and the admissible small cutoffs of the [fixed-input calculation](fixed_input_parallel_section.md). Put $z=4\kappa\log N$ on fine periods $9\mid N$. For each $p>0$ there is $c>0$ independent of the fine links $U$, their number, and the tag, such that the actual outgoing connection $V$ satisfies, for sufficiently large $N$,
$$
 \Pr\!\left[\operatorname{Re}L_2(m;U,V)\ge c I
       \text{ for all }m\ge-c\ \middle|\ U\right]\ge1-N^{-p}.
$$
Here $L_2=D_1+Q_2^\dagger Q_2$ is the original second lifted matrix, and $\operatorname{Re}$ denotes its Hermitian part. In particular $\|L_2^{-1}\|\le1/c$ on this event. The event contains all of the indicated masses simultaneously, including $m=-12/(25\beta)$ eventually, with $\beta=4\log N$. The theorem concerns the forward normalized gauge transition at fixed input. [October sampling law](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L74) · [Physical two-step matrices](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md)

**Outgoing probability.** Condition on a complete original tag. The independent fundamental noises have probability Haar density $e^{-z|v-1|^2/2}/Z(z)$, where the chord is the Euclidean quaternion distance. Call a final cell good when all of its $4\cdot2\cdot3^3=216$ internal intermediate bonds have noise chord at most $\delta=1/128$. If $v_0>0$ denotes the probability Haar volume of the cap of radius $\delta/2$, then
$$
 Z(z)\ge v_0e^{-z\delta^2/8},\qquad
 \Pr[\text{cell fails}\mid U,\text{tag}]
 \le216 v_0^{-1}e^{-3z\delta^2/8}\le N^{-\kappa\delta^2}
$$
eventually. Different cells depend on disjoint noises, including those near a seam. Choose an integer $A\ge1$ with $\kappa\delta^2 A^4\ge p+4$. On every final coordinate circle divide $N/9$ sites into intervals of length from $A$ to $2A-1$ by adding the remainder to one interval. For $N/9\ge A$ their products partition the torus. Each product has at least $A^4$ cells. A union bound over at most $N^4$ products gives probability at most $N^{-p}$ that one product has no good cell, first conditionally on the tag, then after its original joint integration.

**One good cell suffices.** Let $P$ be the union of fine nine-cells in one such product. Use its fine rectangle padded on every side by $r=3(J+3)+4$, and let $d$ be the square root of twice the internal Wilson kinetic energy there. Denote by $B$ the norm of the first blocking residual $Q_1x-\sqrt3 y$ in $P$. In a good cell let $Z=\|(Q_2y)_C\|$ be its actual second row and $x(0)$ its central fine spinor. Each actual intermediate link in this cell differs by chord at most $11/256+1/128$ from a true fine path of length at most $L=72(J+3)+3$. A path of at most four steps has adjoint error at most $8(11/256+1/128)=13/32$. Repeating the [tagged path inequality](../reviews/quantitative_predictor_paths.md) with actual links and all weights $q^k=1$ gives
$$
 \frac92\|x(0)\|\le9\sqrt3 Z+B+36(L+1)d.
$$
A monotone fine path from this center to any site in $P$ has length at most $72A$. Cauchy–Schwarz bounds its transported spinor difference by $\sqrt{72A}\,d$. The fine rectangle contains at most $(18A)^4$ sites. Thus
$$
 \|x_P\|\le(18A)^2[2\sqrt3 Z+2B/9+(8(L+1)+\sqrt{72A})d],
 \qquad \sqrt3\|y_P\|\le\|x_P\|+B .
$$
Here and below $y_P$ denotes the intermediate spinor over the same rectangle. The seam sign is trivialized on its lift to the fine cover. For fixed $A,J$ the padded rectangle embeds for all sufficiently large periods.

Each fine bond lies in at most $(2r+1)^4$ padded rectangles, since each such rectangle has a distinct unpadded rectangle meeting the fine cube of radius $r$ about the same bond endpoint. The first residuals partition, and only one second row in each product is needed. Squaring the preceding bounds, summing and using $d^2=2W_{\rm box}$ therefore gives a constant $c=c(A,J)>0$, which can be reduced to $1/49$, such that the massless joint form satisfies
$$
 W(x)+\|Q_1x-\sqrt3 y\|^2+\|Q_2y\|^2\ge c(\|x\|^2+\|y\|^2).
$$
The original first lift $L_1=D_W(m)+Q_1^\dagger Q_1$ has Hermitian part at least $(2/49+m)I$. Add $m\|x\|^2$ to the joint form and substitute $x=\sqrt3 L_1^{-1}Q_1^\dagger y$. The result is the stated inequality for the sampled matrix, with no commutation of an inverse and an expectation.

**Negative test mass on good fine fields.** Suppose a fixed fine field has $\operatorname{Re}D_W(m)\ge hI$ with $h>0$. On *every* outgoing field the joint form is at least $h\|x\|^2+\|Q_1x-\sqrt3 y\|^2\ge 3h\|y\|^2/(1+h)$, by $\|Q_1\|\le1$ and scalar Cauchy–Schwarz. For $h\ge c'/\beta$, $m\ge-c$, and any fixed exponent $s>0$, this gives
$$
 \mathbb E[\|L_2(m)^{-1}\|^s\mid U]\le c^{-s}+N^{-p}\left(\frac{1+h}{3h}\right)^s .
$$
The original conditional forest gives such $h$ throughout $-12/(25\beta)\le m\le0$ on its good fine set. The estimate integrates the entire outgoing law at each such $U$. Control on the other fine fields at negative mass requires the original cofactor weights. [Conditional fine-sector estimate](conditional_angular_forest.md) · [Independent probability estimate and explicit sampled constant](../reviews/sampled_superbox_gap.md)
