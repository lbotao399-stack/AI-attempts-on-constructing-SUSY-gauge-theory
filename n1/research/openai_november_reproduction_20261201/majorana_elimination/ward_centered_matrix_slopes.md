# Exact centered current derivatives at fixed thermal spin matrices

Wilson–Majorana B08.3.3, [Issue 107][issue], input [40207844][input]. The November QCD marked insertion uses the same carried density as its vacuum, and the chiral SU(5) reading divides by the partition of that history. Here the two clover currents use the original adjoint Majorana vacuum $Z_m$ and the antiperiodic time seam. The common positive real matrix measure comes from the Wilson transfer identity. [QCD calibration][qcd] · [SU(5) normalized reading][su5] · [Wilson two-spin measure][wilson]

At clock $t=N/3$ let $A=\operatorname{Re}G_+(t)$ and $B=\operatorname{Re}G_-(t)$ be the real electric–magnetic spin matrices. Write $\partial G_\pm$ for their centered time derivatives. At finite transition energy $E$, put $n=N-2t>1$ and $y=e^{-nE}$. The forward weight is positive and the reverse weight is $y$ times the forward weight. Thus $A,B$ are positive semidefinite with the same kernel. Both derivatives must annihilate that kernel. In the following formulas restrict to its orthogonal complement. The zero-dimensional case has zero current matrices.

Set $T=A^{-1/2}BA^{-1/2}$ on this support. Normalize the forward matrix measure by congruence with $A^{-1/2}$ and denote it by $d\Sigma(y)$. The four measured matrices give
$$
\int d\Sigma=I,\qquad \int y\,d\Sigma=T,\qquad
 -A^{-1/2}\partial G_+A^{-1/2}=\int f(y)\,d\Sigma,\qquad
 A^{-1/2}\partial G_-A^{-1/2}=\int yf(y)\,d\Sigma ,
$$
where $f(y)=(y^{-1/n}-y^{1/n})/2$ is the [signed transition slope][scalar]. Assume finite neighboring readings. For the prospective derivatives form the two Jensen differences
$$
 X=-A^{-1/2}\partial G_+A^{-1/2}-f(T),\qquad
 Y=T f(T)-A^{-1/2}\partial G_-A^{-1/2}.
$$
**Exact test.** The four real symmetric matrices admit a common positive matrix measure on finite energies if and only if $X,Y\succeq0$, their kernels coincide, and $T$ preserves this common kernel. Every feasible quadruple has a finite atomic representation. For fixed $A,B$ the closure allows every pair $X,Y\succeq0$ on their common support.

## Necessity and equality

For $\lambda>0$ consider the resolvent difference
$$
 R_\lambda=\int (y+\lambda)^{-1}d\Sigma-(T+\lambda I)^{-1}.
$$
Its quadratic form on $v$ is the integral of the squared norm of $v/(y+\lambda)-(T+\lambda I)^{-1}v$ in the positive form $(y+\lambda)d\Sigma$. Expansion uses only the zeroth and first moments. Hence $R_\lambda\succeq0$. For $\alpha=1/n$, the scalar identity
$$
 \int_0^\infty \frac{\lambda^{\alpha-1}}{y+\lambda}\,d\lambda
 =\frac{\pi}{\sin(\pi\alpha)}y^{\alpha-1}
$$
and spectral calculus give
$$
 X=\frac{\sin(\pi\alpha)}{2\pi}\int_0^\infty
 (\lambda^{-\alpha}+\lambda^\alpha)R_\lambda\,d\lambda,\qquad
 Y=\frac{\sin(\pi\alpha)}{2\pi}\int_0^\infty
 \lambda(\lambda^{-\alpha}+\lambda^\alpha)R_\lambda\,d\lambda .
$$
Indeed $y/(y+\lambda)=1-\lambda/(y+\lambda)$ and $y^2/(y+\lambda)=y-\lambda+\lambda^2/(y+\lambda)$. Integrate first over a compact $\lambda$ interval and take the limits in the four power representations. The neighboring readings bound the moments of orders $-\alpha,\alpha,1-\alpha,1+\alpha$. Both displayed weights are strictly positive. Continuity in $\lambda$ makes both kernels the intersection of the kernels of all $R_\lambda$.

Write $d\Sigma=M(y)\,d\operatorname{tr}\Sigma$ with $M(y)\succeq0$. For $v$ in that intersection the squared-norm identity gives
$$
 M(y)^{1/2}\left(\frac{v}{y+\lambda}-(T+\lambda I)^{-1}v\right)=0
$$
almost everywhere, simultaneously for positive rational $\lambda$. Both sides are rational functions of $\lambda$. If $P_j$ is the spectral projection of $T$ for eigenvalue $j$, the residue at $-j$ gives $M(y)^{1/2}P_jv=0$ for $y\ne j$. Thus the same identity holds with $P_jv$ in place of $v$, and every $P_j$ preserves the common kernel. This proves the stated invariance.

## Exact realization

The spectral measure of $T$ realizes $X=Y=0$. For arbitrary $X,Y\succeq0$, put matrix weights $2s^\alpha X$ at $s$ and $2s^{1+\alpha}Y$ at $1/s$, with $0<s<1$. Their zeroth and first moments tend to zero. Their contributions to the last two integrals in the first display tend respectively to $X$ and $-Y$. Subtract the two atoms' zeroth and first moments from $I,T$ to obtain residuals $A_s,B_s$. Both are positive definite for small $s$. Supply the residual moments by the spectral measure of $A_s^{-1/2}B_s A_s^{-1/2}$ conjugated by $A_s^{1/2}$. Its two slope integrals tend to $f(T),Tf(T)$ by continuity on a compact positive spectral interval. This proves density by finite measures with the prescribed centers held exactly fixed.

The set of finite atomic pairs is convex at these centers. Every positive definite pair lies in the interior of a small simplex of positive definite pairs. Approximate its finitely many vertices by attainable pairs closely enough that the fixed pair remains inside, then take its barycentric combination. This gives exact finite realization in the interior. On a common invariant kernel use the spectral measure of the restriction of $T$. On its orthogonal complement the restricted differences are both positive definite, so the interior construction applies. Their direct sum completes the boundary proof.

## Sharp bound for the original Ward numerator

In the full-rank case let $w=(1,1)^{\mathsf T}$ be the original electric-plus-magnetic source, $e=(1,0)^{\mathsf T}$ the electric source, and $p_\pm=w^{\mathsf T}G_\pm(t)w$. The two measured mixing-current readings $\tau_1,\tau_2$ fix
$$
 e^{\mathsf T}\partial G_+w=(\tau_1+\tau_2)/2,\qquad
 e^{\mathsf T}\partial G_-w=(\tau_1-\tau_2)/2 .
$$
When $\tau_1-\tau_2\ge0$ and $-(\tau_1+\tau_2)\ge0$, the supremum over all common positive measures with these centers and mixing readings is
$$
 \boxed{\displaystyle
 \sup\frac{P}{Z_m^2}
 =w^{\mathsf T}A^{1/2}
 \big[(\tau_1-\tau_2)I+(\tau_1+\tau_2)T\big]\,
 \sinh\!\left(\frac{\log T}{n}\right)A^{1/2}w .}
$$
Indeed $P/Z_m^2=(\tau_1-\tau_2)\partial p_+-(\tau_1+\tau_2)\partial p_-$. Positivity of $X,Y$ gives the upper bound. For either physical difference $A^{1/2}XA^{1/2}$ or $A^{1/2}YA^{1/2}$, prescribe any strictly positive $ww$ entry. Its $ew$ entry is fixed by the mixing reading. Choose the $ee$ entry greater than the square of its $ew$ entry divided by its $ww$ entry. The two differences are now positive definite in the basis $(w,e)$, so the exact realization applies. Sending the two positive entries to zero attains the supremum in the limit. If either derivative coefficient is negative, increasing its loss without bound gives supremum $+\infty$. At rank one both derivatives have the same matrix direction, and the [original determinant identity][diagonal] gives $P=0$.

For an exact test family take $A=I$, $B=\operatorname{diag}(1/2,5/4)$ and $(\tau_1,\tau_2)=(-1/2,-3/2)$. Interior realization supplies these readings at every $n>1$. Then $p_+=2$, $p_-=7/4$. The original mass-spinor readings are $c_1=p_+-p_-=1/4$ and $c_2=p_++p_-=15/4$. Consequently
$$
 \frac{\widehat\delta}{Z_m^2}=c_1\tau_2-c_2\tau_1=\frac32,\qquad
 \sup\frac{P}{Z_m^2}=\frac32 f(5/4),\qquad
 n\frac{P}{\widehat\delta}\le -n\sinh\!\left(\frac{\log(5/4)}{n}\right)
 \le-\log(5/4).
$$
The scalar bound from the full source alone is $(3/2) f(7/8)>0$. The two separate current matrices determine the negative sign in this example.

The [sharp one-clock threshold](ward_one_clock_sharp_sign.md) uses the two mixing readings and only the earlier electric and full-source norms. It gives an independent calibration across the whole mass cap.

## A bound in physical units from the measured matrices

If $b=-(\tau_1+\tau_2)>0$ and $c=(\tau_1-\tau_2)/b>0$, then
$$
 n\,\frac{P}{Z_m^2}\le
 -n\sinh\!\left(\frac{\log c}{n}\right)\frac{\widehat\delta}{Z_m^2}
 -2b\,w^{\mathsf T}(B-cA)(B+cA)^{-1}(B-cA)w .
$$
The inverse here is taken on the common support. Indeed, the derivative of $n\sinh(\log y/n)$ is $\cosh(\log y/n)/y\ge1/y$. Also $(y-c)\log(y/c)\ge 2(y-c)^2/(y+c)$ by integrating $1/y$, or by differentiating $\log x-2(x-1)/(x+1)$. It follows that
$$
 (c-y)n\left[\sinh\!\left(\frac{\log y}{n}\right)
            -\sinh\!\left(\frac{\log c}{n}\right)\right]
 \le -\frac{2(y-c)^2}{y+c}.
$$
Apply this scalar inequality to $T$ in the sharp bound. Congruence by $A^{1/2}$ sends $(T-cI)^2(T+cI)^{-1}$ to $(B-cA)(B+cA)^{-1}(B-cA)$. The constant term uses $b(cp_+-p_-)=-\widehat\delta/Z_m^2$.

In particular, if $\tau_1=0$ and $\tau_2<0$, then $c=1$. The [earlier electric norms](ward_electric_short_clock_margin.md) give a quantitative estimate even when $(B-A)w=0$. At every regular reading $\widehat\delta\ne0$ the central matrix term alone gives
$$
 n\,\frac{P}{Z_m^2}
 \le -2b\,w^{\mathsf T}(B-A)(B+A)^{-1}(B-A)w
 \le -\frac{2b(p_--p_+)^2}{p_-+p_+}<0 .
$$
The last inequality uses Cauchy–Schwarz and $\widehat\delta/Z_m^2=b(p_--p_+)$. Even when $(B-A)w=0$, the numerator is strictly negative at these mixing readings: equality in the original integral would force the full-source measure onto $y=1$, where $f(1)=0$. Positivity then makes its mixed electric derivative zero, contradicting $e^{\mathsf T}\partial G_+w=-b/2$. In this case the full-rank supremum is zero. A cutoff-uniform physical margin for B08.3.3 still requires bounds on the measured matrices and mixing readings on the actual interacting trajectory.

## Calibration on the archived negative-mass fields

At $N=36$, $t=n=12$, $m=-1/2592$ and $\beta=4\log36$, use all 36 source origins on each of stored chains $1,5,6$ with respective field probabilities $5/24,2/24,17/24$. Keep the Wilson weights of their fundamental lifts. At the central clock take the symmetric part of each ordered real matrix. For $\tau_1,\tau_2$ use the original ordered electric-to-full insertion. Enlarge **each of the six central entries and the two mixing readings independently** by $1/(2\cdot10^9)$ beyond its certified interval. Both central matrices are positive definite throughout this box, so the interior construction realizes its eight readings by a projected thermal law.

For every common thermal law in the box the rational bounds are
$$
 378300\le 10^{18}\frac{\widehat\delta}{Z_m^2}\le401801,\qquad
 10^{18}\,n\frac{P}{Z_m^2}\le-3225332,\qquad
 n\frac{P}{\widehat\delta}\le-\frac{8027}{1000}.
$$
To bound the matrix term from below, test Cauchy–Schwarz on the electric-minus-magnetic vector $(1,-1)^{\mathsf T}$. To bound the positive scalar term use $1<c^{-1/12}\le5/4$. Throughout the box $0<p_-<p_+$ and $\widehat\delta>0$, so the earlier scalar Jensen upper bound is positive. Before symmetrization, the absolute difference between the two ordered central cross entries in spin $+$ exceeds $151942/10^{12}$. Whether the unrestricted Wilson means lie in the eight-coordinate box remains open. [Field archives and their other moment constraints](ward_matrix_moments.md) · [Rational replay](check_ward_centered_matrix_slopes.py)

## All masses in the period-36 cap

For each $|m|\le 1/2592$, average the four origins $0,9,18,27$ on chains $1,4,6$ with probabilities $8/24,11/24,5/24$, including their Wilson-weighted fundamental lifts. At that same mass form the six symmetric center entries and the two ordered mixing readings. Allow an additional $1/(2\cdot10^9)$ in either direction independently in each coordinate.

Every common thermal measure in this mass-dependent box satisfies
$$
 884941\le 10^{18}\frac{\widehat\delta}{Z_m^2}\le1009360,\qquad
 10^{18}n\frac{P}{Z_m^2}\le-3151722,\qquad
 n\frac{P}{\widehat\delta}\le-\frac{3129}{1000}.
$$
The first two matrices are positive definite throughout, and the test on the electric–magnetic vector $(4,-3)^{\mathsf T}$ gives the stated bound. Thus a regular physical mass zero anywhere in the cap must leave its eight-coordinate box in at least one reading. The bare coupling and physical period are fixed here.

The [31 new seven-core jobs](ward_mass_bank36.json.xz) and the [previous chain-3, origin-27 calculation](ward_mass_planes.md) cover all eight fields and the four origins. Use seven mass nodes $j/10368$ for $j=-4,-3,-2,0,2,3,4$. The positive spatial floor at every origin exceeds $1/100$. The [resolvent interpolation remainder](ward_mass_planes.md#mass-interpolation-of-the-original-resolvent) applies with the least of the four floors on each field. On every width-$1/10368$ cell the rational Bernstein coefficients enclose the mean of each ordered current. Add the original field-specific lift allowance, then project to the eight readings. The computation keeps the measured gauge fields fixed as the valence mass varies. Whether the unrestricted, mass-dependent signed gauge law enters a box is the open calibration estimate. [Exact cap replay](check_ward_mass_bank.py)

Human operator Li Botao. OpenAI Codex derivation. Separate internal OpenAI Codex reviewers checked the exact matrix test and the physical sign bound, and independently replayed the archived fields and interval estimates.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/40207844df10285832ed7317ed1839e76dce8350
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[wilson]: positive_diagonal_ward_sign.md#a-common-positive-measure-at-both-neighboring-clocks
[scalar]: three_readings_negative_ward_signal.md#thermal-slopes-at-the-same-cutoff-and-mass
[diagonal]: positive_diagonal_ward_sign.md
