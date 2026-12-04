# Two earlier clover differences for the negative Ward endpoint

Wilson–Majorana B08.3.3, [issue 107][issue], input [c55384d7][input]. At $m=-1/2592$, $N=3t$ and $\beta=4\log N$, use the original signed-vacuum-normalized temporal-spin Gram. The November [QCD transported insertion][qcd] carries the marked density. The [chiral normalized integral][su5] divides the transported mark by its own partition. All readings below use this same vacuum. The gauge average is taken before multiplying the two histories in $P$.

Let $h=2048$ lattice steps and $l_0=t-4h$. Write $D_\sigma$ for the dominant diagonal and $U_\sigma$ for the minority diagonal in each temporal spin, in the notation of the [physical diagonal comparison][prior]. The dominant clover is electric at $+$ and magnetic at $-$. Suppose $t\ge2^{22}$, the two $D_\sigma(l_0)$ are positive, their ratio belongs to $[1/4,4]$, and in each spin the original readings obey

$$
 \frac{D_\sigma(l_0+h)-D_\sigma(l_0+2h)}{D_\sigma(l_0)}\ge\frac29,
 \qquad
 \frac{U_\sigma(l_0)}{D_\sigma(l_0)}\le\frac1{32}.                 \tag{1}
$$

Then the physical numerator at the prescribed clock satisfies

$$
 \frac{h^2 P(t)}{Z_N^2D_+(l_0)D_-(l_0)}\le-\frac1{41472}.       \tag{2}
$$

The last reading in (1) is at $t-4096$. There is no centered derivative among the inputs.

## Sharp positive-transfer estimate for one measured difference

For a single diagonal $G$ with $G(l_0)>0$, use its positive thermal spectral measure at $l_0$, divided by $G(l_0)$. A forward transition of absolute energy $x$ has $X=e^{-hx}$ and contributes $X-X^2$ to the normalized difference at $l_0+h,l_0+2h$. A reversed transition contributes $e^{hx}-e^{2hx}\le0$. Assign $X=1$ to reversed transitions for this inequality. Thus the mean of $X(1-X)$ bounds the measured normalized difference from above, at every cutoff. The forward contribution to $h(-\partial G(t))/G(l_0)$ is the mean of $h\sinh(-\log X/h)X^4$, with value zero at $X=1$. Here $\partial$ is the original centered difference.

For $0<y\le1/4$ put $q(y)=(1-\sqrt{1-4y})/2$, the smaller root of $X(1-X)=y$. For $0<X<1$ one has

$$
 \frac{h\sinh(-\log X/h)X^4}{X(1-X)}
 =\frac12\int_{-1}^1\!ds\int_0^1\!da\,
          \frac{X^{3+s/h}}{a+(1-a)X}.
$$

Indeed the first integral gives the hyperbolic sine divided by its argument, and the second gives $-\log X/(1-X)$. For $\alpha=3+s/h\ge2$, differentiation gives a nonnegative first derivative of $X^\alpha/[a+(1-a)X]$. Its second derivative has the sign of
$$
 \alpha(\alpha-1)a^2+2\alpha(\alpha-2)a(1-a)X
 +(\alpha-1)(\alpha-2)(1-a)^2X^2.
$$
The integral is nonnegative, increasing and convex. Composing it with the increasing convex function $q$ and multiplying by $y\ge0$ preserves these properties. Its continuous product at zero is zero. Since $X\ge q(X(1-X))$, Jensen's inequality yields the sharp lower bound at any normalized measured difference $0<d\le1/4$:
$$
 \frac{h(-\partial G(t))_{\rm forward}}{G(l_0)}
 \ge h\sinh(-\log q(d)/h)q(d)^4.                                  \tag{3}
$$
One forward spectral atom at the smaller root attains (3) in the positive moment problem. At $d=2/9$ the root is $1/3$, and (3) is greater than $1/81$ since $\log 3>1$.

## The two physical spin rows

For a forward atom, $\sinh x\,e^{-4hx}\le xe^{-(4h-1)x}\le1/[e(4h-1)]$. By (1), the minority forward slope in units $D_\sigma(l_0)/h$ is at most $h/[32e(4h-1)]<1/324$. Forward slope weights are nonnegative. In their Gram norm the full clover is the sum of its dominant and minority clovers. The reverse triangle inequality bounds its forward squared norm below by $(1/9-1/18)^2=1/324$. The forward dominant minus minority squared norm is at least $1/81-1/324=1/108$.

For any of these sources, pair each reversed transition with the [opposite-spin forward transition][thermal]. Relative to that opposite-spin early weight, its derivative at $t$ costs at most $\sinh x\,e^{-(N-t-l_0)x}\le1/[e(t+8191)]$. The full early norm in the opposite spin is bounded by twice the sum of the two diagonal norms there, hence by $(33/4)D_\sigma(l_0)$. The opposite early norm of the same single clover is at most $4D_\sigma(l_0)$. The reflected minority derivative has favorable sign in the dominant excess. Using $e>8/3$ and $t\ge2^{22}$ therefore gives the physical bounds
$$
 \frac{-h\partial p_\sigma(t)}{D_\sigma(l_0)}\ge\frac1{648},
 \qquad
 \frac{-h\partial(D_\sigma-U_\sigma)(t)}{D_\sigma(l_0)}\ge\frac1{128},
$$
where $p_\sigma$ is the full clover norm. In the [original two-spin identity][spin] each of the two products enters $P/Z_N^2$ with negative sign when written as full slope times opposite dominant excess. Their sum gives (2).

## A regular negative endpoint from the same clocks

Assume in addition that $t\ge2^{28}$ and $U_\sigma(l_0)/D_\sigma(l_0)\le\epsilon=2^{-16}$ at both spins. Then
$$
 \frac1{52500}<
 \frac{h\widehat\delta(t)}{2Z_N^2D_+(l_0)D_-(l_0)}
 <\frac1{42},\qquad
 \frac{P(t)}{\widehat\delta(t)}\le-\frac7{13824h}.                    \tag{4}
$$

For a dominant source, (1) gives $\mathbb E[X(1-X)]\ge2/9$ in its early probability. Convexity of the smaller root gives $\mathbb EX\ge1/3$, hence $\mathbb EX^4\ge1/81$. Also
$$
 \frac{1-X^4}{X(1-X)}=1/X+1+X+X^2
 \ge 3/4+1/X+2X\ge 3/4+2\sqrt2>7/2 .
$$
After multiplication the inequality includes $X=0,1$. Thus $\mathbb EX^4\le2/9$. The actual reversed weight grows between $l_0$ and $t$. The increment, divided by the opposite-spin early weight, costs at most $4h/[e(t+8192)]$, by $e^{4hx}-1\le4hx e^{4hx}$. With the early ratio in (1), this adds less than $1/20000$ in units of the same-spin dominant. Therefore $1/81\le D_\sigma(t)/D_\sigma(l_0)<(12/25)^2$.

Log convexity of the minority diagonal between $l_0$ and $N-l_0$ and thermal adjunction give
$$
 U_\sigma(t)/D_\sigma(l_0)\le\epsilon^{1-\theta}4^\theta\le2\epsilon,
 \qquad \theta=8192/(t+16384)<1/18 .
$$
The triangle inequalities for the full norm at $t$ now give $1/100<p_\sigma(t)/D_\sigma(l_0)<1/4$, using the square roots $1/9-1/128$ and $12/25+1/128$.

Write $Q_\sigma$ for the real electric–full pairing. Its forward slope is the electric squared norm plus the real electric–magnetic overlap, in the forward positive slope weights. The latter costs at most $3\sqrt\epsilon/32$ in units $D_\sigma(l_0)/h$ by Cauchy–Schwarz and $h/[e(4h-1)]<3/32$. The reversed electric–full pairing costs at most $8h/[e(t+8191)]$ in these units: in the opposite early norm the electric vector costs at most the square root of the dominant diagonal and the full vector at most twice that square root. The combined error is below $1/2500$. The electric diagonal is dominant in spin $+$ and minority in spin $-$. Consequently
$$
 \frac1{84}<\frac{-h\partial Q_+}{D_+(l_0)}
 <\frac3{32}+\frac1{2500},\qquad
 -\frac1{2500}<\frac{-h\partial Q_-}{D_-(l_0)}
 <\frac{3\epsilon}{32}+\frac1{2500}.
$$
In the original identity $\widehat\delta/(2Z_N^2)=-p_-\partial Q_+-p_+\partial Q_-$, the lower bound is $1/8400-1/10000=1/52500$ in the units of (4). The upper bound is $[(3/32)(1+\epsilon)+2/2500]/4<1/42$. Division of (2) by this strictly positive determinant proves the Ward-mass bound.

In the compact ordered limit, the fixed-offset diagonal calculation gives the two successive dominant ratios $b^h,b^{2h}$ with $b=2591/2592$, vanishing minority fractions and dominant ratio in $[1,2]$ including the spatial zero mode. Since $4/9<b^h<1/2$, the compact difference exceeds $20/81>2/9$. This is a strict margin on the difference of measured diagonals. Establishing (1) and the early ratio on the interacting trajectory remains open. [Fixed-offset compact calculation](ward_clock_strip.md#one-earlier-clock-for-all-sufficiently-large-periods) · [Exact rational constants](check_ward_earlier_current_slopes.py)

Li Botao, human operator. OpenAI Codex, derivation. Distinct OpenAI Codex AI reviewer transfer_review independently checked the spectral reduction, convexity, the reflected endpoint bounds, the determinant normalization and the compact margin. The same reviewer checked (4) and derived the upper bound on the normalized determinant.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c55384d7
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[prior]: physical_cap_diagonal_comparison.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure
