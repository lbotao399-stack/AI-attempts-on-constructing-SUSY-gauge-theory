# The compact Ward zero at every period after the first

Wilson–Majorana B08, [Issue 107][issue]. Input `545fb475`. The November [physical mass calibration][qcd] and [normalized marked reading][su5] require the mass and both currents in the same vacuum. Use the ordinary fundamental Wilson action, the signed adjoint Majorana vacuum $Z_m$, all four leaves in each clover, the full probe and the antiperiodic temporal seam. The clock is $t=N/3$. Write $\mathfrak m_N=P/\widehat\delta$ for the original two-history Ward mass.

For every $N=39,42,45,\ldots$ there exists $g_N^*>0$ such that for **every** $0<g<g_N^*$ the denominator is positive on $|m|\le1/(N+2592)$. There is exactly one zero $m_{*,N}(g)$ on this search interval, it is simple, and
$$
                   -840<N^4m_{*,N}(g)<-760 .
$$
Throughout the closed interval $-840\le N^4m\le-760$ the physical calibration satisfies
$$
 \frac{99}{100}<\partial_m\mathfrak m_N(m,g)<\frac{101}{100},\qquad
 \frac{99}{100}|m-m_{*,N}(g)|\le|\mathfrak m_N(m,g)|
 \le\frac{101}{100}|m-m_{*,N}(g)|.
$$
At the preceding required cutoff $N=36$ the [compact exclusion](fixed_period_compact_ward_sign.md) gives a strictly positive numerator throughout $|m|\le1/2592$ for sufficiently small $g$. Thus the weak-coupling classifications now cover every required period. The [large-period whole-cap theorem](fixed_period_compact_ward_sign.md#exactly-one-physical-zero-on-the-entire-mass-cap-at-large-fixed-period) also excludes additional zeros outside this search interval for sufficiently large fixed $N$.

## Finite pole determinants

Use the [source pole rows (1)](finite_thermal_critical_mass.md#scaling-the-full-thermal-sum) with their common spin/color trace factor suppressed. This factor multiplies each row by six when restoring the [original trace, (4)–(6)][compact]; it cancels in $\mathfrak m_N$. Set $h=1/N$ and $\lambda=Nm$. For spatial momentum $k$ use $y_i=1-\cos k_i$ on spatial axis $i$, $w=\sum_{i\;\mathrm{axes}}y_i$, $A=1+m+w$, the fermion energy $E_{\rm f}$, photon energy $\omega$ and scalar Wilson residue $x$. The exact identities
$$
 \begin{aligned}
 2A(\cosh E_{\rm f}-1)&=m^2+2(1+m)w+
             2\sum_{i<j\;\mathrm{axes}}y_i y_j,\\
 2A\sinh E_{\rm f}\,x&=m(2+m+2w)+w^2+
             \sum_{i\;\mathrm{axes}}y_i^2
 \end{aligned}
$$
follow by expanding $A^2-1-\sum_{i\;\mathrm{axes}}\sin^2 k_i$ for the second and $(A-1)^2+\sum_{i\;\mathrm{axes}}\sin^2 k_i$ for the first. With $c_i=1-y_i/2$, the electric and magnetic mark numerators satisfy
$$
 E-B=\sum_{i\ne j\;\mathrm{axes}}c_i y_j(y_j+w)\ge0 .
$$

Let $p_0,p_1$ denote the half sum and half difference of $N^4p_\pm$ in the divided ordered units. Write $d_0,d_1$ and $x_0,x_1$ for the same two projections of $N^5\partial p_\pm$ and $N^5\partial Q_\pm$, where $Q_\pm$ are the electric–full marks and $\partial$ is the original centered difference. The divided ordered coefficients of $N^{10}P/4$ and $N^9\widehat\delta/4$ are respectively
$$
                 d_1x_0-d_0x_1,\qquad p_1x_1-p_0x_0 .
$$
Here and below the ordered determinants use vacuum units and the common coupling factors have been taken out.

There is an exact sign test on the entire nonnegative bare axis of the finite pole sum. The forward pair has positive weight. Relative to it the reversed fermion and photon arcs have weights $u=e^{-NE_{\rm f}/3}$ and $v=e^{-N\omega/3}$. Write $\alpha=N\sinh E_{\rm f}\cosh\omega$, $\beta=N\sinh\omega\cosh E_{\rm f}$ within this pole calculation. The centered multiplier on arc $f,g\in\{1,-1\}$ is $-f\alpha-g\beta$. Its two odd-parity coefficients after summing four arcs with the minus sign removed are
$$
 \alpha(1-u)(1+v)+\beta(1+u)(1-v),\qquad
 \alpha(1+u)(1-v)+\beta(1-u)(1+v).
$$
Both are positive. Their multipliers in $-x_0$ are $E,C$, and in $x_0-d_0$ they are $B,C$, with $C=B\sinh\omega/\sinh E_{\rm f}$. At zero spatial momentum put $a=1+m$, $v_f=a^{t-1}/(1+a^N)$, $v_r=a^{N-t-1}/(1+a^N)$ and $s_m=N(a-a^{-1})/2$. The compact electric to magnetic covariance is $2:1$ with opposite spin projectors. Hence $x_0=s_m(v_f-v_r)$, $d_0=3x_0/2$ on this mode, with $x_0\le0$ for every $m>-1$. Altogether $-d_0>-x_0>0$, already strictly on an axial nonzero mode.

After dividing out the same positive forward weight and lattice scaling of the plane numerators, each nonzero mode contributes to $x_1,d_1$ the factors $xE$ and $x(E-B)$ times the common positive factor
$$
                \alpha(1+u)(1+v)+\beta(1-u)(1-v).
$$
Its contribution to $(-d_0)x_1-(-x_0)d_1$, **keeping the even rows already summed**, therefore has the sign of
$$
                 x\,\big[(x_0-d_0)E+(-x_0)B\big].
$$
The zero-mode contribution in the same decomposition is $(-d_0+x_0/2)s_m(v_f+v_r)$. For $m\ge0$ the scalar Wilson identity gives $x\ge0$ and $s_m\ge0$. Even at $m=0$ the axial first nonzero mode has $x>0$ and $E,B>0$. This proves $P>0$ in the ordered comparison at every separated required period for all $m\ge0$. At fixed $N$ it yields strict positivity of the actual signed numerator simultaneously on $0\le m\le1/2592$ at sufficiently small positive coupling by the [uniform compact expansion][transfer].

## Uniform enclosures of the zero and its derivative

On $|m|\le1/(N+2592)$ the scaled mass obeys $|\lambda|\le1/(1+2592h)$. On the two narrower faces $m=\mu/N^4$ take $\mu=-840,-760$. Both faces are interior to the search interval because $840(39+2592)<39^4$ and $N^4/(N+2592)$ increases. The following are strict bounds in the divided ordered pole units just specified.

| Quantity | Domain | Bound |
|---|---|---:|
| $p_1x_1-p_0x_0$ | whole search interval | $(45,58)$ |
| $\partial_\lambda(d_1x_0-d_0x_1)$ | whole search interval | $>25$ |
| $d_1x_0-d_0x_1$ | lower, upper search endpoint | $<-1/25$, $>1$ |
| $N^3(d_1x_0-d_0x_1)$ | $\mu=-840,-760$ | $<-300$, $>380$ |
| $\partial_m\mathfrak m_N$ | $-840\le N^4m\le-760$ | $(99/100,101/100)$ |

The [Arb replay](check_ward_all_period_roots.py) covers 22 closed inverse-period cells (eight mass intervals per cell for the derivative) and 29 inverse-period cells for the narrower faces. It treats $N=39,42,45,48$ exactly through the Nyquist boundary with spatial cutoff 24; the cutoff-42 replay does so through $N=84$. Every remaining retained nonzero coordinate has both signs. At $h=0$ all kernels are continued through their removable singularities. For $y_i/h^2$ use $2(\pi j_i)^2[\sin(\pi j_i h)/(\pi j_i h)]^2$ at integer spatial index $j_i$; the sinc function decreases on the retained half-zone. For $N E_{\rm pole}$ use the decreasing quotient $\operatorname{arsinh}(z)/z$ with $z=\sqrt{(\cosh E_{\rm pole}-1)/2}$. For the zero mode,
$$
 \left|\frac{\log(1+m)}m-1+\frac m2\right|
 \le \frac{m^2}{3(1-|m|)} .
$$
For mass differentiation the poles give $\partial_\lambda(NE_{\rm f})=x/A$, $\partial_\lambda(N\sinh E_{\rm f})=x\cosh E_{\rm f}/A$. At the narrower faces divide **both odd centered rows** by $h^3$ before forming the numerator. This uses
$$
 \frac{x}{h^3}
 =\frac{\mu(2+m+2w)+(w/h^2)^2+\sum_{i\;\mathrm{axes}}(y_i/h^2)^2}
        {2A\,N\sinh E_{\rm f}},\qquad
 \frac{s_m}{h^3}=\frac{\mu(2+m)}{2(1+m)} .
$$

For the discarded modes put $l=\max_i|j_i|$, $\xi=l/N$. Each shell has at most $26l^2$ points and $|k|\le11\xi$. The photon satisfies $N\omega\ge4\operatorname{arsinh}(1)l>7l/2$. For $\xi\le1/4$ use $2\sinh(E_{\rm f}/2)\ge\sin(2\pi\xi)/\sqrt A\ge3\xi/2$ since $A\le7+1/39$. For $\xi\ge1/4$, $E_{\rm f}\ge\log A\ge\log(2-1/39)>2/3$. In both cases $NE_{\rm f}\ge4l/3$. Every arc therefore supplies $e^{-29l/18}$.

Here are constants for direct replay of the tail. The source bounds give $E\le16w$, $B\le4w$ and $C\le66w$ using $N\sinh\omega\le22l$ and $N\sinh E_{\rm f}\ge4l/3$. More precisely $w\le60\xi^2$ by $|k|^2\le12\pi^2\xi^2$. Thus each full or mixed amplitude before the pole denominator has magnitude at most $10500\xi^2$. With $A>9/10$, $\cosh E_{\rm f}<6$, $\cosh\omega\le7$ one has $N\sinh E_{\rm f}\le68l$ by the first dispersion identity, and $N|\sinh(fE_{\rm f}+g\omega)|\le610l$. The bound on $\cosh E_{\rm f}$ follows from $\cosh E_{\rm f}\le A/2+2/A$. For the bound on its hyperbolic sine use $2\sinh(E_{\rm f}/2)\le(|m|+w+|k|)/\sqrt A\le34\xi$ and $\cosh(E_{\rm f}/2)<2$. The $N^4$ row pole prefactor stripped of the arc exponent is at most $(9/50)N/\xi$ by $\sinh\omega\ge(7/2)\xi$. This bound allows a factor two of slack relative to the unscaled thermal numerator.

On $l\ge25$ the $\lambda$ derivative of the logarithm of each complete positive arc weight has magnitude below $3$. The spin derivative is bounded by $11/l$, and $|\partial_\lambda C|\le5C/l$ by the differentiated dispersion. Thus an amplitude derivative costs at most $54000\xi^2/l$. The derivative of the centered multiplier costs at most $94$ by $\cosh(E_{\rm f}+\omega)/A<94$. Multiplying the product-rule bounds by $(9/50)N/\xi$, then by the four arcs and the shell count, bounds every scaled row and each differentiated centered row by $5\cdot10^8 l^4e^{-29l/18}$ per shell. For the odd rows divided by $h^3$, $l\ge43$ gives $|x|/h^3\le3125 l^3$ by $w/h^2\le60l^2$ and the displayed Wilson scalar. Those two shell contributions are at most $2\cdot10^{12} l^7 e^{-29l/18}$. In either case the first omitted term divided by one minus the first consecutive-shell ratio bounds the omitted series.

To obtain the mass response throughout the narrower interval, differentiate both product differences in the displayed pole determinant formula before taking their quotient. Since $\lambda=Nm$, the factor $1/N$ in the mass ratio cancels the factor $N$ from differentiation. The 34 further inverse-period cells enclose the full quotient derivative, including the term proportional to the numerator times the denominator derivative away from the root.

At a fixed $N$ the [compact theorem][transfer] is uniform in the whole mass interval with one mass derivative. All five strict estimates survive for sufficiently small $g>0$ in the coupling-divided readings. The positive denominator makes the zero admissible. The numerator has positive derivative throughout and changes sign between the two $N^{-4}$ faces. Integrating the ratio derivative from the zero gives the stated two-sided fit. This proves the claim with the original signed vacuum and both independent histories. For any finite collection of periods from $39$ onward the minimum of $g_N^{*\,2}\log N$ supplies a common positive interval for the running parameter $K$. Its extension to a fixed nonzero $K$ on infinitely many periods remains open; the weak interval at $N=36$ already has positive numerator on the entire original cap.

On the compatible fixed-physical-period tori of the [separated odd-source theorem](../continuum/x3_b08_full_tube_odd_source_vanishing.md), $\beta=4\log(N)/K$ for any fixed $K>0$. Any hypothetical sequence inside this $N^{-4}$ bracket there has $-\beta m\le3360\log(N)/(KN^4)\to0$. The theorem forces its fixed-degree separated odd-source limits to vanish under its stated smearing, support and polynomial-normalization hypotheses. The [all-period source estimate](running_ward_denominator_window.md#several-odd-separated-source-slots-on-arbitrary-periods) gives the same vanishing for the stated fixed-degree local odd slots on every admitted period in this bracket. An interacting calibration that retains a nonzero such limit must leave the bracket on that running trajectory.

The [running determinant estimate](running_ward_denominator_window.md) gives an explicit necessary mass window for maintaining a positive floor in the canonical determinant units on all required periods.

Human operator Li Botao. OpenAI Codex calculation. Internal OpenAI Codex reviewers `transfer_review` and `scope_review` checked the spin parity, finite grids and shell bounds; the latter independently evaluated the period enclosures. Internal reviewer `scoring` checked the nonnegative-mass sign identity and the trace normalization.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b3b30aa366f6eab57bb95daf1226164fc4b7686f/n1/research/stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md
