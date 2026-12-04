# Physical clover lower bounds and the centered Ward mass on a longer range of separations

Wilson–Majorana B08, [issue 107][issue], input `06f2fa4386c78d2372b168042d9f8b9f9cc8034f`. The November [QCD calibration][qcd] transports the inserted density and the [SU(5) marked reading][chiral] divides by its own vacuum. Here the physical vacuum, thermal seam, full spatial clover sum and two independent histories are those of [the signed subpole comparison][mid]. Take $3\mid N$, $\beta=4\log N/K$ with fixed $K>0$, and $-b/\beta\le m\le0$ inside the bare cap, with $0<b<b_{\rm pole}$, the Wilson one-loop coefficient.

## The norm of each propagated current

Let $G_\sigma(j)$ be the signed-vacuum-normalized electric–magnetic current matrix at separated lag $j$ and temporal spin $\sigma$. The massless Wilson–Maxwell matrix is $G_\sigma^{\rm free}(j)$ in the same clover units. Uniformly over disjoint lags through the midpoint and two-current coefficients $v$,
$$
 \left|\sqrt{v^*G_\sigma(j)v/g^2}-
       \sqrt{v^*G_\sigma^{\rm free}(j)v/g^2}\right|
       \le C_{b,K}\beta^{-3/28}\|v\|.                                      \tag{1}
$$

Indeed, use precisely the [two spatial filters and the two-ended inverse estimate, (4)–(7)][filter]. At integer filter radius $H$ the complete source is the sum of its high and low rows. In divided-clover units the squared low-row norm at a disjoint lag is bounded by
$$
 C\{H^{-3}+h+\delta_0 H^2\log(2+\beta)+\delta_0 H^3\}\|v\|^2,
 \qquad \delta_0=\beta^{-1/2},\quad h=[\delta_0\log(2+\beta)]^{2/3}.
$$
Both endpoint orderings obey this bound, hence so does the separated positive thermal Gram form by interpolation between them. The free bound is $CH^{-3}\|v\|^2$. On the same cut the high–high squared norm differs between the two laws by at most
$$
 C\{\delta_0(H^3+H^4)+hH+\delta_0 H^3\log(2+\beta)+H^4\delta_0^{3/2}\}\|v\|^2 .
$$
These are the strict-subpole estimates, with the mass error $|m|H$ paid as in [the full-strip extension][mid]. Write $L_H^2$ for the displayed low bound and $e_H$ for the high discrepancy, each at unit $v$ with the constant included. Taking the difference of the two high norms costs at most $\sqrt{e_H}$. Adding the two low norms by the triangle inequality in the respective propagated Hilbert spaces costs $2L_H$, increasing the common constant to cover the free bound. At $H=\lfloor\beta^{1/14}\rfloor$, $L_H^2+e_H\le C\beta^{-3/14}$. This proves (1).

At each of the four unmixed spin and clover projections separately, put $R=2\lfloor c\beta^{3/56}/2\rfloor$ with $c>0$ sufficiently small at fixed $b,K$. At every integer $R\le j\le\lfloor N/2\rfloor$ the corresponding original diagonal satisfies
$$
 G_{\sigma,ii}(j)\ge c_{b,K}g^2 R^{-4}\exp[-32(j-R)/R],
 \qquad i\in\{E,B\}.                                                       \tag{2}
$$
Here $E,B$ label the original electric and magnetic clovers. Each has squared projection $1/2$ on the leading free direction $(E+B)/\sqrt 2$. Thus at $s=1/2,1,8$ the limit of $R^4G^{\rm free}_{\sigma,ii}(sR)/g^2$ is a strictly positive constant times $s^{-4}$ by the [two-plane residue][band]. In these square-root units (1) costs at most $C R^2\beta^{-3/28}$. Choosing $c$ small retains $G_{\sigma,ii}(8R)<G_{\sigma,ii}(R)/16$, $G_{\sigma,ii}(R/2)<1024G_{\sigma,ii}(R)$, and $G_{\sigma,ii}(R)\ge c_{b,K}g^2R^{-4}$. In the positive transfer measure at $R$, the energy below $1/(8R)$ contributes at most $e^{7/8}G_{\sigma,ii}(8R)$ and the energy above $32/R$ contributes at most $e^{-16}G_{\sigma,ii}(R/2)$. Their sum costs less than half the norm. Propagating the retained band gives (2), including the physical lag $j=N/3-1$.

For the entire matrix use $R=2\lfloor c\beta^{3/112}/2\rfloor$. In the ordered basis $(E+B)/\sqrt2,(E-B)/\sqrt2$, test (1) on $R^2\operatorname{diag}(1,R^2)v$ for each unit $v$. Its cost is at most $CR^4\beta^{-3/28}$. The limiting matrices at the same three lags are the positive matrices $A(s)$ in [the two-plane calculation][band], with the strict form ratios just used. Uniform square-root closeness on the unit sphere preserves all three strict margins for small $c$. Undoing the scaling and propagating the band yields
$$
 G_\sigma(j)\succeq c_{b,K}g^2R^{-8}\exp[-32(j-R)/R]I .
$$
The [signed midpoint bound][mid] and the chord of the logarithm from $j$ to $\lfloor N/2\rfloor$ now imply, for every $0<\gamma<b_{\rm pole}-b$, a unit-step ratio at most $e^{-\gamma/\beta}$ through $j=o(NR/\beta)$, using the respective $R$ for each scalar or matrix assertion. For $j<R$ the fixed-band lower bound (3) of that proof suffices. The absolute bound (2) still allows a decay exponent larger than $N/\beta$ at the prescribed physical cut.

## Centered difference on the original clock

For a positive oriented transfer measure a shift by $x$ multiplies its weight by $e^{-xE}$ at energy $E$. We first compare the centered unit differences of the two high–high readings at integer $R\to\infty$, using the absolute node error $e_H$. Take $p=\lceil6\log_2 R\rceil$, $h_R=\lfloor R/(64p)\rfloor$ and the $2p$ offsets $\pm(2i-1)h_R$, $1\le i\le p$. Eventually $h_R\ge2$. For the node polynomial $\omega$ with these roots, the centered coefficient of the Lagrange interpolant at the positive offset $a=(2i-1)h_R$ is $\omega(1)/[(1-a^2)\omega'(a)]$; the negative offset has opposite coefficient. Direct multiplication gives
$$
 \frac{|\omega(0)|}{|\omega'(a)|}\le
 2h_Rp\left[\binom{2p}{p}/4^p\right]^2\le2h_R.
$$
The factorial denominator is smallest for the innermost pair, and the last inequality follows by multiplying $[(2k-1)/(2k)]^2\le k/(k+1)$. Since $|\omega(1)|\le|\omega(0)|$, the total absolute coefficient is at most $7/h_R$, using the sum of inverse odd squares $\pi^2/8$. Thus errors in the interpolated centered difference cost $Ce_H\log(2+R)/R$.

For each high source separately the derivative of order $2p$ on this interpolation interval divided by $(2p)!$ is at most $(8/R)^{2p}$ times the sum of its norms squared at $\lfloor R/2\rfloor,\lceil3R/2\rceil$. Split the two signs of $E$ and use $u^{2p}/(2p)!\le e^u$ for $u\ge0$. The two endpoint norms are bounded by the thermal estimates above. The real interpolation remainder at either unit offset therefore costs at most $C[(8/R)2ph_R]^{2p}\le C R^{-24}$. Polarization gives the same bounds for all entries.

The low terms can be differenced directly. For $d=\lfloor R/3\rfloor$,
$$
 |\sinh E| e^{-d|E|}\le |E|e^{-(d-1)|E|}\le [e(d-1)]^{-1}.
$$
The original centered multiplier is $-\sinh E$. On each orientation apply Cauchy–Schwarz to the propagated low and high rows at $R-d$ or $R+d$. The free full norm there is $O(R^{-2})$ by the clover residues. Its high norm is at most $C(R^{-2}+L_H)$; the actual high norm is at most $C(R^{-2}+L_H+\sqrt{e_H})$. Including low–low gives the following bounds on the absolute errors in the full divided readings, respectively before and after a centered unit difference:
$$
 C\{e_H+L_H R^{-2}+L_H^2\},\qquad
 \frac C R\{e_H\log(2+R)+L_H R^{-2}+L_H^2\}+C R^{-24}.                 \tag{3}
$$
The first follows by expanding the full norm at $R$ itself; in both bounds $2L_H\sqrt{e_H}\le L_H^2+e_H$.

Choose $H=\lfloor\beta^{5/61}(\log\beta)^{-10/61}\rfloor$. The filter estimates give $e_H\le C\beta^{-21/122}(\log\beta)^{-40/61}$ and $L_H\le C\beta^{-15/122}(\log\beta)^{15/61}$. If
$$
 R^{61}[\log(2+R)]^3=o(\beta^{3/2}),                                   \tag{4}
$$
the undifferenced errors in (3) times $R^7$ and the centered errors times $R^8$ tend uniformly to zero. For $R\le\beta^{1/60}$ each term has spare algebraic decay. Above that scale $\log R$ and $\log\beta$ are comparable, and (4) gives $R=o(\beta^{3/122}(\log\beta)^{-3/61})$. In $R^7 e_H\log(2+R)$ the net logarithmic exponent is $1-21/61-40/61=0$; in $R^5 L_H$ it is $-15/61+15/61=0$.

Use the original centered full-spatial Ward numerator $P$ and denominator $\widehat\delta$, each divided by the two signed vacua. With $b_0=9/(32\pi^2)$ from the [free trace calculation][trace], substitution of (3) into its six physical readings gives, uniformly on the strict subpole strip,
$$
 \frac{R^{13}P}{(4g^2)^2}\longrightarrow336 b_0^2,
 \qquad
 \frac{R^9\widehat\delta}{(4g^2)^2}\longrightarrow32 b_0^2>0,
 \qquad
 R^4(P/\widehat\delta-m)\longrightarrow\frac{21}{2}.                     \tag{5}
$$
Here $R^4|m|\to0$ by (4). The sign in (5) is positive at these growing separations. The four-reading comparison giving a negative sign at $N/3$ on the interacting endpoint remains open.

## Original slopes and products at the physical cut

Write $t=N/3$ and take $R=2\lfloor c\beta^{3/56}/2\rfloor$ as in (2), decreasing $c$ if necessary. For each pure clover and for the full source $E+B$ in either spin, write $D$ for its positive diagonal. At times $4R,8R$ the free ratio $D^{\rm free}(8R)/D^{\rm free}(4R)$ tends to $1/16>e^{-3}$, by the same positive leading coefficient. The square-root error (1) retains this strict inequality and the lower bound $D(8R)\ge c' g^2R^{-4}$. Log convexity extends the secant past $8R$ to give
$$
 D(t)\ge c' g^2 R^{-4}\exp[-3(t-8R)/(4R)] .                              \tag{6}
$$

For any fixed $\eta>0$ consider the transfer energies outside
$$
  -(3/8+\eta)/R\le E\le(3/4+\eta)/R .
$$
The forward tail at $t$ is bounded by its value at a fixed disjoint clock $l_0$ times $\exp[-(3/4+\eta)(t-l_0)/R]$. The reverse tail is bounded by its value at $N-l_0$ times $\exp[-(3/8+\eta)(N-t-l_0)/R]$. Both endpoint norms grow at most polynomially in $N$. The same bounds at $t\pm1$, changing the exponents by at most $(3/4+\eta)/R$, also control the absolute centered multiplier $|\sinh E|$ at $t$. Since $N-t=2t$, dividing by (6) makes both tails exponentially small in $N/R$. On the retained interval the centered multiplier is $-\sinh E$, so
$$
 -\frac34\le\liminf\frac{R\,\partial D(t)}{D(t)}
 \le\limsup\frac{R\,\partial D(t)}{D(t)}\le\frac38 .                        \tag{7}
$$
The constants use the indicated fixed choice of $c$. In the opposite direction there is also an exact reflection bound. Write $D_{-\sigma}(t)$ for the *same* source in the other spin at this time. A negative energy of magnitude $x$ contributes its opposite-spin weight times $e^{-(N-2t)x}$, by [thermal adjunction][reflection]. Dropping the negative derivative from positive energies gives
$$
 \partial D_\sigma(t)\le
 \frac{[(N-2t-1)/(N-2t+1)]^{(N-2t)/2}}{\sqrt{(N-2t)^2-1}}\,D_{-\sigma}(t).
$$
Indeed $\sinh(x)e^{-(N-2t)x}$ attains its maximum at $\tanh(x)=1/(N-2t)$.

At this same physical cut put $p_\sigma=(1,1)G_\sigma(t)(1,1)^T$, the full norm. It satisfies $p_\sigma\le2\operatorname{tr}G_\sigma(t)$. The [original two-history identity][products] writes $P$ as the difference of the two products of one full derivative and the other spin's electric-minus-magnetic derivative. It writes $\widehat\delta$ as the negative sum of the products of one full norm and the other spin's derivative of its full plus electric-minus-magnetic reading. Using (7) on each unmixed or full derivative in these identities gives
$$
 \limsup\frac{R^2 |P(t)|}
 {\operatorname{tr}G_+(t)\operatorname{tr}G_-(t)}\le\frac94,
 \qquad
 \limsup\frac{R |\widehat\delta(t)|}
 {\operatorname{tr}G_+(t)\operatorname{tr}G_-(t)}\le9 .                    \tag{8}
$$
The first coefficient is $4(3/4)^2$. The second is $(3/4)(2\cdot 2^2+2\cdot2)$. All factors in (8) are on the unrestricted interacting measure; a lower bound on their signed ratio requires additional spectral or clover information.

Human operator Li Botao. OpenAI Codex derived the propagated norm, interpolation and differentiated low-row estimates. Internal OpenAI Codex reviewer transfer_review independently checked the original source split, interpolation coefficients, signed energy orientations and band exponents. [Exact arithmetic replay](check_subpole_clover_norms.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[mid]: subpole_midpoint_current_rates.md
[filter]: full_spatial_ward_mass.md
[trace]: spatial_window_ward_mass.md#temporal-ward-quotient
[band]: full_spatial_physical_clock.md#oppositely-oriented-bands-in-the-physical-wronskian
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77

[reflection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure
[products]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra

## A longer interval with positive signed Ward denominator

Work on the same strict subpole strip with both products divided by the two signed vacua. At every growing integer separation $R$ satisfying $R^2\beta^{-3/28}\to0$,
$$
 \frac{R^9\widehat\delta(R)}{(4g^2)^2}\longrightarrow 32b_0^2
 =\frac{81}{32\pi^4}.
 \tag{9}
$$
There are constants $c>0$ and $C>1$ depending only on the fixed strip and coupling parameter such that, for all sufficiently large $N$ and $R$ with $R\le c\beta^{3/56}$,
$$
 C^{-1}\le \frac{R^9\widehat\delta(R)}{(4g^2)^2}\le C,\qquad
 \left|\frac{P(R)}{\widehat\delta(R)}-m\right|
 \le C\left(R^{-3}+R\beta^{-3/28}\right).                              \tag{10}
$$
In (9), $b_0=9/(32\pi^2)$ uses the same spin traces as (5). The sign in (10) is for the original signed, gauge-integrated denominator. The physical separation $N/3$ lies beyond this interval.

To prove (9), write $p_\sigma$ for the squared full $E+B$ norm in temporal spin $\sigma$. At every fixed real $z>0$, the square-root estimate (1) and the [free spin traces][trace] give
$$
 \frac{R^4p_\sigma(\lfloor zR\rfloor)}{4g^2}\longrightarrow 2b_0 z^{-4}.
$$
Indeed the scaled norm error is at most $C R^2\beta^{-3/28}$, and $p_\sigma=(c_2+\sigma c_1)/2$ in the original trace ordering. The transfer representation of $p_\sigma$ is a positive sum or integral of exponentials, so successive first differences increase. At $H=\lfloor aR\rfloor$, $0<a<1$, the centered difference $\partial p_\sigma(R)$ lies between $[p_\sigma(R)-p_\sigma(R-H)]/H$ and $[p_\sigma(R+H)-p_\sigma(R)]/H$ for $H\ge1$ (the centered difference averages the two unit slopes). Multiplication by $R^5/(4g^2)$ followed by $N\to\infty$ and $a\downarrow0$ gives $-8b_0$. At fixed $a=1/2$, for $R\le c\beta^{3/56}$, the scaled square-root errors are bounded by $C c^2$. Choosing $c$ small preserves strictly negative bounds for both chords in these units and positive lower and upper bounds for the scaled $p_\sigma(R)$. The free limits used here hold also at $R\pm\lfloor aR\rfloor$ by the same residue calculation.

The electric-minus-magnetic diagonal reading $G_{\sigma,EE}-G_{\sigma,BB}$ is the real inner product of $E+B$ with $E-B$ in that spin. At each of the two lags $R\pm\lfloor R/3\rfloor$, the [two-plane residue][band] bounds their free norms by $CgR^{-2}$ and $CgR^{-4}$ respectively. Estimate (1) adds $Cg\beta^{-3/28}$ to each. Advancing one step in oriented energy $E$ multiplies the spectral weight by $e^{-E}$. Split the centered multiplier $-\sinh E$ into positive and negative energy ranges. Relative to the appropriate one of the two lags, its absolute value costs at most $1/[e(\lfloor R/3\rfloor-1)]$, by the estimate preceding (3). Cauchy–Schwarz on each range yields
$$
 |\partial(G_{\sigma,EE}-G_{\sigma,BB})(R)|
 \le \frac{C g^2}{R}(R^{-2}+\beta^{-3/28})(R^{-4}+\beta^{-3/28}).
$$

In the [original spin algebra][products] the leading denominator is $-p_+\partial p_--p_-\partial p_+$. Each of its other two terms is one full norm times the opposite spin's electric-minus-magnetic derivative. Relative to $g^4R^{-9}$ these terms cost at most $C(R^{-2}+R^2\beta^{-3/28})$ in (10). This tends to zero in (9), giving $2(2b_0)(8b_0)=32b_0^2$. In (10) the same error is bounded by $C(R^{-2}+c^2)$ and preserves a positive floor after decreasing $c$. Each numerator term is one full derivative times the other spin's electric-minus-magnetic derivative. Dividing by the floor gives $|P/\widehat\delta|\le C(R^{-3}+R\beta^{-3/28})$. Finally $|m|\le b/\beta\le C R^{-3}$ in this range. This proves (10) uniformly in the bare mass.

OpenAI Codex derived (9)–(10). Internal OpenAI Codex reviewer `transfer_review` independently checked the divided spin normalization, convex secants, two lag estimates, determinant sign and the distinction between the two windows.

There is a further cancellation when $R^4\beta^{-3/28}\to0$. Take the orthonormal ordered basis $(E+B)/\sqrt2,(E-B)/\sqrt2$ and $D_R=\operatorname{diag}(1,R^2)$ as in [the two-plane residue][band]. At each fixed $z>0$, (1) compares the square roots of the quadratic forms of $R^4D_RG_\sigma(\lfloor zR\rfloor)D_R/(4g^2)$ with their free values at a cost $C R^4\beta^{-3/28}$ on unit test vectors. For a lag $zR$, rescaling the radial integral in that residue gives
$$
 b_0 A(z)=b_0\begin{pmatrix}z^{-4}& z^{-6}/2\\z^{-6}/2&35z^{-8}/64\end{pmatrix}.
$$
The first diagonal is half the full spin norm and fixes the common factor $b_0$. For each fixed real test vector the scaled quadratic form is convex in the clock. The chord argument at $z=1$ gives its centered derivative after multiplying by $R$, with limit the quadratic form of $b_0 A'(1)$. Applying this to the two basis vectors and their sum recovers the real off-diagonal by polarization. The unscaled real off-diagonal is $(G_{\sigma,EE}-G_{\sigma,BB})/2$. Consequently in **both** spins
$$
 \frac{R^6(G_{\sigma,EE}-G_{\sigma,BB})(R)}{4g^2}\to b_0,\qquad
 \frac{R^7\partial(G_{\sigma,EE}-G_{\sigma,BB})(R)}{4g^2}\to -6b_0.
$$
In $R^{12}P/(4g^2)^2$ the two products each tend to $(-8b_0)(-6b_0)$. Their difference tends to zero. By (9) and $R^3 |m|\le bR^3/\beta\to0$,
$$
 R^3\left(\frac{P(R)}{\widehat\delta(R)}-m\right)\longrightarrow0
 \qquad (R\to\infty,\ R=o(\beta^{3/112})).                               \tag{11}
$$
Internal OpenAI Codex reviewer `transfer_review` supplied (11).
