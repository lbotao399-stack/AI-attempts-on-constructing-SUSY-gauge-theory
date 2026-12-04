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

For the threshold $2/9$ there is also an algebraic proof of the slope bound $1/81$. With $X=e^{-hx}$ the forward kernel exceeds or equals $2X^4(1-X)/(1+X)$, since $h\sinh(x)\ge hx=-\log X\ge 2(1-X)/(1+X)$. Subtract $(13/36)X(1-X)-11/162$ from this rational lower bound. Multiplication by $324(1+X)$ gives
$$
 (3X-1)^2[11+(1-X)(72X^2+48X+11)]\ge0 .
$$
Averaging in the early probability yields $(13/36)(2/9)-11/162=1/81$. The [Lean proof](WardMomentExtrema.lean) checks the rational support and the discrete centered kernel for every integer $h$ in Lean 4.32.0 with mathlib at revision 81a5d257.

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

## An earlier test at the running gluino mass

At the original $2/9$ drop, [the interval certificate and counterexample](ward_earlier_drop_purity.md) prove a positive denominator at minority fraction $1/96$ and exhibit a negative denominator below $1/80$. The following test uses the shape of the dominant spectrum to admit the larger fraction $1/32$.

Keep the signed partition $Z_N$, the clovers and both histories of (1). At $m=-d$, write $M=-\log(1-d)$ and let $h$ be the nearest integer to $\log(2)/M$. This section also applies to any integer $h\ge1024$ with $t\ge65536h$. At $l_0=t-4h$ retain the positivity and ratio $[1/4,4]$ of the two dominant norms. In each spin assume
$$
 \frac{D_\sigma(l_0+h)-D_\sigma(l_0+2h)}{D_\sigma(l_0)}
 \ge\frac14-2^{-26},\qquad
 U_\sigma(l_0)\le D_\sigma(l_0)/32.                         \tag{5}
$$
Then the original two-history determinant and quotient obey
$$
 \frac{29}{174720}
 <\frac{h\widehat\delta(t)}{2Z_N^2D_+(l_0)D_-(l_0)}
 <\frac1{100},\qquad
 \frac{P(t)}{\widehat\delta(t)}\le-\frac{100}{1053h}.        \tag{6}
$$
The last reading is $2h$ steps before the physical insertion.

Divide each spin's early spectral inner product by $D_\sigma(l_0)$, so its dominant vector has squared norm one. A forward energy $x\ge0$ has $X=e^{-hx}$. Its contribution to the deficit from $1/4$ is $(X-1/2)^2$ per unit dominant weight. A reverse energy of magnitude $x$ costs $1/4+e^{2hx}-e^{hx}\ge1/4$. With $s=2^{-13}$ the forward mean square deviation is at most $s^2$, and the early reverse dominant weight is at most $4s^2$. The early minority norm is at most $r=9/50$ since $1/32<r^2$.

The forward physical level kernel is $X^4$. The forward centered slope kernel in units of $1/h$ is
$$
 g(X)=h\sinh(-\log X/h)X^4
 =\tfrac12\int_{-1}^{1}(-\log X)\,X^{4+v/h}\,dv .
$$
Both kernels vanish at zero. Their Lipschitz constants on $[0,1]$ are at most $4$ and $2$, respectively. For the latter, differentiating the integrand costs at most $1+5\sup_{0<X\le1}X^2(-\log X)=1+5/(2e)<2$. Write $K=g(1/2)$; $\log 2>2/3$ and $h\sinh((\log2)/h)\le\sinh(\log2)=3/4$ give $1/24<K\le3/64$. For either kernel the error from its midpoint value, applied to the forward dominant vector, has norm at most its Lipschitz constant times $s$. Pairing with the minority vector multiplies this error by at most $r$. The forward minority slope is bounded by $h/[e(4h-1)]$ times its early squared norm, hence by $1/256$.

For a reverse level, the increase from $l_0$ to $t$ per unit opposite-spin early weight is at most $4h/[e(t+4h)]$ by $1-e^{-4hx}\le4hx$. The reverse slope costs at most $h/[e(t+4h-1)]$ in the same units. Write $v=h/t\le1/65536$. The full reverse level increase in same-spin dominant units is at most $16v(1+r)^2$, and the reverse electric–full slope has magnitude at most $4v(1+r)$ by the opposite-spin early Gram inequality.

For the lower bound on $p_\sigma(t)$ keep the forward dominant contribution, subtract twice the maximum forward interference, and discard the nonnegative reverse full norm. For the upper bound combine the early forward and reverse minority weights before using $1/32$. The reverse early interference costs at most $4sr$. Setting $L=1/16+4s$ gives
$$
 \frac1{26}
 < \frac1{16}-4s-\frac{s^2}{4}-2rL
 \le \frac{p_\sigma(t)}{D_\sigma(l_0)}
 \le L(1+2r)+\frac1{32}+4s^2+4sr+16v(1+r)^2
 <\frac18 .
$$
Write $Q_\sigma$ for the electric–full real pairing. Its dominant electric component in spin $+$ gives
$$
 \frac{-h\partial Q_+}{D_+(l_0)}
 \ge K(1-r)-2s(1+r)-4s^2K-4v(1+r)>\frac1{30}.
$$
In spin $-$ the forward electric square is nonnegative, so
$$
 \frac{-h\partial Q_-}{D_-(l_0)}
 \ge-r(K+2s)-4v(1+r)>-\frac1{112}.
$$
Upper bounds on the two slopes are $(K+2s)(1+r)+4v(1+r)$ and $r(K+2s)+1/256+4v(1+r)$, both positive with sum less than $2/25$. Substitution in the denominator identity above gives the lower bound $1/(26\cdot30)-1/(8\cdot112)=29/174720$ and the upper bound $(2/25)/8=1/100$. In the same units the full negative slope and the dominant-minus-minority negative slope satisfy
$$
 \frac{-h\partial p_\sigma}{D_\sigma(l_0)}
 \ge (1-4s^2-2r)K-2s(1+2r)-(1+r)^2/32768>1/39,
$$
$$
 \frac{-h\partial(D_\sigma-U_\sigma)}{D_\sigma(l_0)}
 \ge (1-4s^2)K-2s-(3/32)/32-1/32768>1/27 .
$$
For the first bound retain the forward dominant and subtract twice its maximum forward interference. For the second use $h/[e(4h-1)]<3/32$, valid for $h\ge1024$ by $e>27/10$, and discard the favorable reflected minority. The reflected unit-norm price in these bounds is at most $4h/[e(t+4h-1)]<1/32768$. In each spin $2Q_\sigma-p_\sigma$ is the electric diagonal minus the magnetic diagonal. The two-spin numerator is consequently minus the sum of each full slope times the opposite dominant-minus-minority slope. This gives $h^2P/[Z_N^2D_+(l_0)D_-(l_0)]<-2/1053$ and proves (6).

The finite constants hold more generally when the larger of the two early dominant ratios, multiplied by $h/t$, is at most $1/16384$. Only reverse terms use the ratio. The increase and slope bounds above retain their respective maxima under this replacement.

If the measured drops tend to $1/4$, the early minority fractions tend to zero, $h\to\infty$ and $h/t\to0$, the same estimates give in each spin
$$
 \frac{p_\sigma(t)}{D_\sigma(l_0)}\longrightarrow\frac1{16},\qquad
 \frac{-h\partial p_\sigma(t)}{D_\sigma(l_0)}
 \longrightarrow\frac{\log 2}{16}.
$$
Indeed the full forward slope differs from the dominant slope by at most twice the forward mixed bound and the forward minority bound. The reverse full slope is bounded by $4v(1+r)^2$. The normalized electric–full slope has that same limit in spin $+$ and tends to zero in spin $-$. The original determinant identities give
$$
 \frac{h^2P}{2 Z_N^2D_+(l_0)D_-(l_0)}
 \longrightarrow-\frac{(\log 2)^2}{256},\qquad
 \frac{h\widehat\delta}{2 Z_N^2D_+(l_0)D_-(l_0)}
 \longrightarrow\frac{\log 2}{256}.
$$
Thus at the prescribed $d=12/(25\beta)$, $\beta=4\log N$, the early diagonal conditions imply $\beta P/\widehat\delta\to-12/25$ since $h/\beta\to25\log2/12$.

**Compact reference.** For $0<d\le1/2592$ and $Nd\to\infty$, $h=O(1/d)=o(N)$ on the selected clocks. For each fixed nonzero spatial Fourier label the [Wilson pole equation](finite_thermal_negative_ward.md#pole-and-spatial-zero-mode) gives $0\le E_{\rm f}-M\le C|k|^2/d$ by $\sinh M\ge d$, where $k$ is its lattice momentum. Thus $N(E_{\rm f}-M)\to0$. The wrong spin fraction is at most $8|k|^2/d^2$ and the reverse arc vanishes. Multiply each compact dominant norm at clock $l$ by $(1-d)N^4e^{Ml}$ in the compact clover units. The factor $1-d$ removes the common zero-momentum residue dependence. On the three clocks $l/N\to1/3$. Each fixed nonzero mode therefore has the same limit at each clock and the same leading weight in both dominant spins. The [uniform cap bounds](physical_cap_diagonal_comparison.md#running-masses-on-the-same-family) give a summable majorant $C(1+|i|)e^{-c|i|}$ for spatial Fourier labels $i\ne0$. The compact zero mode contributes time-independent positive limiting strengths in the ratio $2:1$. Hence the dominant ratio stays inside $(1/4,4)$ eventually, the minority fractions vanish and the two compact normalized drops equal $e^{-hM}(1-e^{-hM})+o(1)$. Rounding $h$ gives
$$
 |e^{-hM}-1/2|\le\tfrac12[(1-d)^{-1/2}-1]<2^{-13}
$$
uniformly on the cap, with a strict uniform margin at its upper endpoint. This proves (5) in the ordered reference for all sufficiently large periods. At the running mass these drops converge to $1/4$. For the **interacting** signed measure the normalized drops and minority norms at these clocks remain to be bounded. [Exact constants](check_ward_earlier_drop_bounds.py) · [Lean proof of the earlier-drop kernel](WardMomentExtrema.lean)

Li Botao, human operator. OpenAI Codex, derivation. Distinct OpenAI Codex AI reviewer transfer_review independently checked the spectral reduction, convexity, the reflected endpoint bounds, the determinant normalization and the compact margin. The same reviewer checked (4), the moving-clock spectral estimates and compact limit, and supplied the stronger slope and ratio bounds in (6).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c55384d7
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[prior]: physical_cap_diagonal_comparison.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure
