# Transport between physical sea masses through Wilson Pfaffian zeros

Wilson–Majorana B08/C14, [Issue 107][issue], input [fbbc584b][input]. The November [QCD transported mark][qcd] multiplies the insertion by its own density, and the [chiral normalized functional][su5] satisfies the unit identity. We compare the absolute normalizations needed to recover signed readings at different masses. Use normalized pure Wilson probability $\mu$ at a single fixed stiffness on the original thermal lattice and the oriented Pfaffian $p_m$. Its degree in mass is $D=6N^4$. Write $L(m)=\int |p_m|\,d\mu$. The flat thermal field ensures $L(m)>0$ on the bare cap.

For any ordered finite mass partition of the cap, the total $L^1(\mu)$ change of the **signed** density divided by its absolute integral satisfies
$$
 \sum_{i\;{\rm consecutive\ masses}}
 \left\|\frac{p_{m_{i+1}}}{L(m_{i+1})}-\frac{p_{m_i}}{L(m_i)}\right\|_1
 \le \frac{\pi^2}{2\log 2}\,D .                                           \tag{1}
$$
Any two bare masses can be joined by at most $64D$ steps using their intermediate physical absolute sea laws, with acceptance means greater than $15/17$ in both directions at every step. The [direct likelihood](absolute_sea_mass_crossing.md) between distinct negative masses has infinite second moment.

**Proof of (1).** On the finite real span of the mass coefficients take a random linear functional $T$ with characteristic function $\mathbb E e^{iT(f)}=e^{-\|f\|_1}$. To construct it, approximate a basis simultaneously in $L^1$ by simple functions on finite partitions. On each partition use one independent standard Cauchy variable per cell, multiplying the cell value by its measure. Independence gives the desired exponential with the simple-function norm. The characteristic functions of the joint basis vectors converge to a function continuous at the origin. The continuity theorem for characteristic functions gives the joint law on the finite basis, hence the linear functional. Every unit vector for $\|\cdot\|_1$ has a continuous standard Cauchy marginal.

For unit vectors $f,g$ put $\lambda=\|f-g\|_1$. For nonzero real $x,y$ there is a scalar identity
$$
 \int_0^\infty\log\left|\frac{x+ty}{x-ty}\right|\frac{dt}{t}
 =\frac{\pi^2}{2}\operatorname{sgn}(xy).
$$
Rescale by $|x/y|$ and fold the part above one by inversion. For positive $xy$ the integral is $2\int_0^1\log((1+t)/(1-t))\,dt/t=4\sum_{j\ge0\;{\rm odd\ reciprocal\ squares}}(2j+1)^{-2}=\pi^2/2$. Changing the sign of $xy$ reverses the logarithm. Its sign is constant in $t$, so its absolute integral is $\pi^2/2$ even when $x,y$ are dependent random variables with nonzero marginals almost surely. Apply Fubini at $x=T(f)$, $y=T(g)$. Since each nondegenerate projection is a standard Cauchy variable times its scale, its logarithmic absolute moment is the logarithm of its scale. The standard law is invariant under inversion and has an integrable absolute logarithm. Thus
$$
 \mathbb E\operatorname{sgn}(T(f)T(g))=\frac2{\pi^2}
 \int_0^\infty\log\frac{\|f+tg\|_1}{\|f-tg\|_1}\,\frac{dt}{t}.
$$
A degenerate linear combination at a single $t$ can be omitted. Subtract the formula from the diagonal $g=f$ and divide by two. The logarithmic difference is the sum of two nonnegative terms by the triangle and reverse triangle inequalities. Keeping the term with $\|f-tg\|_1$ gives
$$
 \Pr[\operatorname{sgn} T(f)\ne\operatorname{sgn} T(g)]
 \ge \frac1{\pi^2}\int_0^\infty\log\frac{\|f-tg\|_1}{|1-t|}\,\frac{dt}{t}
 \ge \frac{2\log 2}{\pi^2}\lambda .                                        \tag{2}
$$
For the last inequality put $s=1-t$ on $1-\lambda/2<t<1$. There $\|f-tg\|_1\ge\lambda-s$, and the integral is at least $\int_0^{\lambda/2}\log((\lambda-s)/s)\,ds=\lambda\log 2$. Substitution $t\mapsto1/t$ and exchange of $f,g$ give the second copy. For $\lambda=0$ the inequality is immediate.

For each mass partition, $T(p_m)$ is a real polynomial of degree at most $D$. Almost surely it is nonzero at all the finitely many partition nodes. Every opposite-sign pair of successive values requires a distinct interior real root. The expected sum of sign disagreements is at most $D$. Applying (2) at the partition nodes proves (1).

**Sampled partition ratios.** The curve is continuous in $L^1$, and (1) bounds its total variation. Its accumulated length is continuous, since the variation of a continuous bounded-variation path has no atoms. Divide it into $J=64D$ intervals of equal length, skipping constant portions as necessary. The $L^1$ distance at adjacent nodes is strictly below $1/8$, since $\pi^2/(2\log 2)<8$. At adjacent masses $s,t$ select a rational scale $r>0$ satisfying the single integral inequality
$$
 \int |p_s-rp_t|\,d\mu <
 \frac{L(s)+rL(t)}{16}.                                                     \tag{3}
$$
At the exact scale $L(s)/L(t)$ this is the strict distance inequality. By continuity, rational internal masses and rational scales satisfying (3) exist, keeping the prescribed endpoints. They can be found without supplying any partition ratio. Enumerate rational node and scale tuples and refine the [binomial polynomial and Wilson–Haar cubatures](joint_mass_ward_proposal.md) in parallel stages for the three absolute polynomial integrals in (3). At least one tuple passes after finite refinement at each prescribed cutoff with computable endpoints and stiffness. The cost of this preprocessing can be large.

For a field drawn at $s$ record $X=\min(1,r|p_t|/|p_s|)$. For an independent field drawn at $t$ record $Y=\min(1,|p_s|/(r|p_t|))$. Values at a zero sampling density are immaterial. Their expectations are the common integral of $\min(|p_s|,r|p_t|)$ divided by $L(s)$ and $rL(t)$, respectively. Equation (3) bounds this common integral below by $15[L(s)+rL(t)]/32$ and bounds each divisor above by $17[L(s)+rL(t)]/32$. Hence
$$
 \min(\mathbb E X,\mathbb E Y)>15/17,\qquad
 \frac{L(t)}{L(s)}=\frac{\mathbb E X}{r\,\mathbb E Y}.                    \tag{4}
$$
An unbiased estimator of (4) also controls the reciprocal of the small-step normalization. Use $n$ independent fields for the sample mean of $X$. Independently on the other side, accept each fresh field with probability $Y$, using an independent uniform variate. Let $T_n$ be the total number of fields through the $n$th acceptance. It is the sum of $n$ independent geometric waiting times with success probability $\mathbb E Y$. Hence $T_n/n$ is unbiased for $1/\mathbb E Y$ with relative variance $(1-\mathbb E Y)/n$. The sample mean of $X$ has relative variance at most $(1-\mathbb E X)/(n\mathbb E X)$. Multiply these independent estimates by $1/r$ and use fresh fields at every step. The resulting product is unbiased for the full absolute partition ratio. Its relative variance and expected total number of fields satisfy
$$
 \frac{\operatorname{Var}(\text{product})}{(\mathbb E\,\text{product})^2}
 \le \exp\!\left[\left(\frac{2}{15}+\frac{2}{17}\right)\frac Jn\right]-1,
 \qquad \mathbb E(\text{field count})\le\frac{32}{15}Jn .
$$
Taking $n=J$ bounds the relative variance below $1/3$ at every cutoff. The waiting times have unbounded support. These bounds count independent equilibrium fields and exclude the cost of selecting nodes or generating each draw.

The sign is retained in (1). Give each absolute-law field its Pfaffian sign. The total variation distance of the laws on fields **and their sign** equals half the signed $L^1$ distance, by adding the variations on the two sign sheets. Coupling adjacent marked laws by their common part therefore gives an expected number of changes at most $\pi^2D/(4\log2)$ on any finite ordered mass grid. Multiplying a one-history oriented cofactor estimate by an independent ratio estimate preserves its signed mean in the converted units. When two histories each require the same ratio, use a fresh independent ratio estimate for each factor. A squared estimate from one bridge would add its variance. A finite second moment for the cofactor itself is supplied separately. The [marked proposal](joint_mass_ward_proposal.md) bounds these readings. The signed cancellation at the lower endpoint remains open.

[Exact finite checks](check_physical_sea_mass_bridge.py). Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer `transfer_review` derived (1)–(2). Internal reviewer `scope_review` independently checked the Cauchy integral, root count and variation, and supplied the scalar logarithm identity and (3)–(4).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fbbc584be2d1fafa08311858cb1c562321fceddb
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L29
