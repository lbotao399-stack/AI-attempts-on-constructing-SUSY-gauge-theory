# Mean second lift with its absolute two-block Majorana weight

On the same tori and fixed October patches as in the [Wilson-law estimate](wilson_mean_gap.md), integrate the final gauge link field. Fix $b>0$ and set the first outgoing noise stiffness to $z=b\beta$, with $\beta$ the Wilson inverse coupling. For every sufficiently large $\beta$, uniformly in volume and $-1/2592\le m\le0$,
$$
\mathbb E_{|\operatorname{Pf}(C_{01}\mathcal L)|}\operatorname{Re} L_2
\ \ge\ \frac1{72}I .
$$
The probability includes the Wilson density, the true tag-summed first kernel and the absolute joint fermion body of [PR 167, equations (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md). The second outgoing kernel integrates to one. Here the fermion weight acts on the very intermediate field appearing in $L_2$.

**Entropy with the true tags.** Write $V_0,V_1,V_2$ for the fine, intermediate and final site counts. The bare probability prior samples $U$ by product Haar, the tags by the normalized October likelihood at $U$, and the intermediate bonds $V$ by product Haar. Let $N$ be the sum of prices of intermediate links relative to their own tagged predictions. The normalized weighted law has density proportional to
$$
 e^{-\beta\,\mathrm{energy}(U)-zN}
 \left|\operatorname{Pf}(C_{01}\mathcal L)/\operatorname{Pf}(C_{01})\right|
$$
against this prior. The per-link Haar denominator of the original noise has no dependence on links or tags and cancels. The absolute Pfaffian ratio is $|\det\mathcal L|^{1/2}$. The block row $(Q_1,-\sqrt3 I)$ has norm at most two, the second Gram has norm at most one, and the Wilson operator has norm at most 13. Therefore this ratio is at most $18^{6(V_0+V_1)}$.

Put $c=8/(3\pi^3)$. For $\beta,z\ge1$ restrict each fine link angle to $[0,\beta^{-1/2}]$ relative to identity and each outgoing link angle to $[0,z^{-1/2}]$ relative to its prediction. Conditional Haar at fixed fine field and tags gives prior probability at least
$$
 (c\beta^{-3/2})^{4V_0}(cz^{-3/2})^{4V_1}.
$$
On this set $\beta\,\mathrm{energy}(U)\le48V_0$ and $zN\le2V_1$. The predictor bound in the [single-patch calculation](wilson_mean_gap.md#a-single-fine-nine-cell) applies directly in the identity frame with fine chord $\delta=\beta^{-1/2}$. Hence every adjoint fine and intermediate link is within $1/2232$ of its coherent flat counterpart for sufficiently large $\beta,z$ at fixed patch. The common thermal seam is kept on both fields. PR 167's coherent-domain bound $\operatorname{Re}\mathcal L\ge I/72$ gives an absolute Pfaffian ratio at least $72^{-6(V_0+V_1)}$. [Coherent two-block lower bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L409-L507)

The lower partition estimate on this set, the pointwise upper Pfaffian bound, and nonnegativity of relative entropy against the normalized prior yield
$$
\begin{aligned}
\beta\mathbb E\,\mathrm{energy}(U)+z\mathbb E N
 &\le 6(V_0+V_1)\log(18\cdot72)+48V_0+2V_1\\
 &\quad+4V_0\log(\beta^{3/2}/c)+4V_1\log(z^{3/2}/c).
\end{aligned}
$$
At a zero of the Pfaffian the entropy integrand uses the continuous value of $x\log x$ at zero.

**Simultaneous local control.** Retain the constants $D,\epsilon,\kappa,K$ of the Wilson-law proof. A final cell is good when every enclosing fine plaquette has chord at most $\epsilon/2$ and each of its 216 intermediate internal bonds has chord error from its own tagged prediction at most $\eta=\kappa/64$. The first condition bounds the actual first-cell and predictor errors in the joint form by $\kappa/4$. The second condition bounds the extra adjoint link error by $2\eta$, the block-row error by $8\eta$ and its Gram error by $16\eta=\kappa/4$. The coherent reference uses the full flat cell projection. Its internal-edge inequality (22) bounds the fine residual after square completion by $(1/20+m)\|x\|^2$. Equation (25) therefore bounds the **local** joint form below by $(3/5)(1/20-1/2592)=643/21600$ times its joint squared norm. Conditional on the stated good data, the sampled local joint form retains $643/21600-\kappa/2$. Every other cell still contributes at least $m$ times the cell norm squared. [Flat internal-edge argument, equations (21)–(26)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L416-L503)

Translations by whole nine-cells preserve the Wilson density, tag likelihood, noise, and absolute Pfaffian. Thermal seam translations act by conjugation on the spinor blocks. A fine plaquette belongs to at most $(D+1)^4$ enclosing boxes; distinct second cells have disjoint internal intermediate links. Since chord squared is twice the price, summing indicators and dividing by $V_2$ gives, for each fixed cell,
$$
\mathbb P(\mathrm{bad})\le
 \frac{8(D+1)^4}{\epsilon^2 V_2}\mathbb E\,\mathrm{energy}(U)
 +\frac{2}{\eta^2 V_2}\mathbb E N .
$$
Here $V_0/V_2=9^4$ and $V_1/V_2=3^4$. By the entropy bound the right hand side tends to zero uniformly in the torus along $z=b\beta$. The pointwise exponential majorant for $\sqrt3 L_1^{-1}Q_1^\dagger y$ from the Wilson-law proof is independent of all links and tags. It therefore applies also under this correlated probability. Scale both good-cell tolerances by $t$ with $0<t\le1$. Their total joint error is at most $t\kappa/2$ and the displayed bad-cell probability bound gains a factor $t^{-2}$. For each fixed $t$ it still tends to zero. The lower bound on the mean Schur quadratic form divided by $\|y\|^2$ is then
$$
\frac{643}{21600}-\frac{t\kappa}{2}
-\left(\frac{643}{21600}-\frac{t\kappa}{2}+\frac1{2592}\right)
  (1+3K^2)\mathbb P(\mathrm{bad}).
$$
Take the lower limit in $\beta$ at fixed $t$ and then send $t$ to zero. Uniformly over the admitted volumes and masses the lower limit of the minimum eigenvalue of the mean is at least $643/21600>1/72$. At each fixed finite pair of stiffnesses the [least singular value under the same absolute weight](joint_pfaffian_boxes.md) tends to zero with growing volume. The signed source normalization and its mass derivative in the Ward condition require estimates on cancellations.


**Original bare Majorana weight.** The same spectral lower limit holds if the incoming fine law instead carries $|\operatorname{Pf}(C D_W(m;U))/\operatorname{Pf}(C)|$ and the outgoing transition is sampled normally. The argument also covers the pure Wilson law by setting this weight to one. For the bare Pfaffian, a single link appears in at most twelve matching edges and has quaternion degree at most 24. The [one-link interpolation proof](joint_pfaffian_boxes.md#an-explicit-haar-fraction) actually gives
$$
\int_{t\le r}|P|\,d\mathrm{Haar}\ge c_{24}(r)|P(1)|.
$$
Indeed the full-circle supremum there bounds the value at angle zero in every direction. Iterate this inequality over all $4V_0$ fine links. At the identity field the free Wilson matrix at every momentum has singular values at least $|\sin p_0|$, since the squared singular value is the Wilson mass term squared plus the sum of the squared momentum sines. For even time period $T$, the antiperiodic momenta $p_0=(2j+1)\pi/T$ obey
$$
\prod_{\substack{0\le j<T\\\mathrm{thermal\ modes}}}
 \left|\sin\frac{(2j+1)\pi}{T}\right|=2^{2-T}.
$$
In fact $e^{2ip_0}$ ranges twice over the roots of $X^{T/2}+1$, whose product of distances to one is two on a single traversal. The absolute free Pfaffian ratio is therefore at least $2^{-6V_0}$, uniformly through $m=0$. With $r=\beta^{-1/2}$ the partition function against the same normalized tag and Haar prior is at least
$$
 e^{-48V_0-2V_1}(c z^{-3/2})^{4V_1}
 c_{24}(\beta^{-1/2})^{4V_0}2^{-6V_0}.
$$
The bare Pfaffian ratio is at most $13^{6V_0}$. In the interpolation constant $n=48$, so $c_{24}(r)$ is a positive constant times $r^{49}\sin^2(r/2)$; its logarithmic loss grows at most linearly in $\log\beta$. Relative entropy therefore bounds $[\beta\mathbb E\,\mathrm{energy}(U)+z\mathbb E N]/V_2$ by a constant times $1+\log\beta$ along $z=b\beta$. This gives the same vanishing bad-cell probability. The bare weight is invariant under translations through whole nine-cells including the spin seam. The localized Schur argument is unchanged. For the trivial weight the direct fine Haar-ball probability suffices in place of interpolation.
