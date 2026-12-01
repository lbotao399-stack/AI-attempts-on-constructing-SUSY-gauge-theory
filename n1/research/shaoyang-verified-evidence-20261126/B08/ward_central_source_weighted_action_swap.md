# B08: source-weighted central action swap for the six bare channels

**Scope.** Fixed $N=42$, a specified central annulus, original Wilson action and clovers; frozen central Pfaffian cofactor. Compare only the action exponential with the leading Gaussian model while keeping the same source polynomials and coordinate domain on both sides. This gives a quantitative absolute channel contribution, not a relative signed Ward margin. Pins: [PR81 original channel definitions and scaling](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L3-L51), [Stage30 exact clover](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/stage30_20261124/wilson/ward/current_and_ward.md#L48-L78). Use the two companion estimates [actual central action](ward_central_action_remainder.md) and [six-channel clover/cofactor remainder](ward_central_six_channel_insertion_remainder.md).

## Genuine electric $\tau_1$ insertion and the local-rank leverage

Keep the sink $\partial_0^c T_0$ and the electric probe $\chi^E$ with original trace $C$ (the same bound also applies to trace $C\gamma_0$). Both sink and source have three electric planes. Retain each shifted sink as a whole row with coefficient $+1/2$ or $-1/2$. In the clover model $F_0$ include the full constant commutator rather than silently dropping the order-$q$ term. The frozen cofactor at the central background $\xi$ satisfies
$$
 \|\mathcal C(\xi,m)\|\le 21P_m(\xi),\qquad |m|\le1/2592.
$$
Indeed its full Pfaffian is positive and the actual central thermal singular gap is at least $2\sin(\pi/(2N))-|m|>1/21$ (the stated dimensionless mass and original antiperiodic seam are used).

Write $F_{0,E}$ for the three electric planes including all three colors. The sink sum is a row operator with disjoint spin-color sites in its domain. Its norm is at most $\sqrt{3\sum_{x\text{ at }t\pm1}|F_{0,E}(x)|^2}$, while the probe row norm is at most $\sqrt3|F_{0,E}(0)|$. The spin trace costs four. Thus after the prescribed $N^5/g^2$ scaling, the absolute source product in a weighted integral is dominated by $252N^{13/2}P_m(\xi)$ times the weighted local second moments of $F_{0,E}/g$: apply the geometric-to-arithmetic mean bound to the sink spatial mean and the probe norm square. This estimate accommodates both shifted sinks separately by their absolute coefficients, not by applying a derivative to an averaged curvature.

At a fixed cone axis and longitudinal coordinate, let $v\in\mathbb R^6$, $y$ be the actual mean-zero transverse coordinates, and put $x=\|v\|^2$, $q=g/r^2$. Let $L_E$ pick the linearized three electric clovers at one site. The original Hessian is $H_0=d_1^*d_1$ on the transverse space, where $d_1$ is the coefficient-normalized lattice curl. Each individual real plane-color component of $L_E$ is a four-leaf extraction of $d_1$ with Euclidean row norm $1/2$. Consequently, under the normalized Gaussian with exponent $\lambda E_0$,
$$
 W_E:=\operatorname{Tr}\!\left(L_E(\lambda H_0)^{-1}L_E^*\right)
 \le \frac9{4\lambda}.
$$
This follows because $d_1H_0^{-1/2}$ is an isometry on the transverse domain. It is an actual local covariance bound (nine components), rather than use of the $O(V)$ vector norm for each clover. It holds independently of site and applies to the two shifted rows.

With $P$ the leading constant cone form and $Q$ its parallel quadratic-cross term as in the physical action note, $P\le4x$, $Q\le x^2/3$, and the two constant contributions are orthogonal in color. Hence
$$
 |F_{0,E}/g|^2\le 2\|L_Ey\|^2+2P+2q^2Q
 \le 2\|L_Ey\|^2+8x+\tfrac23x^2
 =: \mathcal W_E .
$$
The last inequality uses $q\le1$ on the named annulus. It is intentionally an absolute envelope across the whole mass interval and does not claim that the projected signed mean has this size.

## Actual covariance trace and mixed weighted moments

Use $R_c=10^{-11}$, $r_*=R_c/4$, $\sqrt g\le r\le r_*$, $\lambda=1-1764R_c$, $h=\lambda(4/441)$ and $C=(\lambda H_0)^{-1}$. The mass of the normal Gaussian at $\lambda E_0$ divided by the corresponding mass at $E_0$ is $<4/3$ by the companion action bound. Let $T$ be the following momentum-shell upper bound for $\operatorname{Tr}C$:
$$
 T=\frac{9N^2}{16\lambda}\sum_{j=1}^{N/2}\left(64j+\frac{16}{j}\right)
 <14{,}727{,}298.
$$
Indeed the original periodic nonzero Fourier symbol is $4\sum_\mu\sin^2(\pi k_\mu/N)$ with nine modes per nonzero momentum. For the shell $\|k\|_\infty=j$, it is at least $16j^2/N^2$, and there are at most $(2j+1)^4-(2j-1)^4=64j^3+16j$ momenta. This bound requires no continuum Gaussian replacement beyond the pinned $H_0$ model.

Write $u_i=\prod_{j=0}^{i-1}(6+2j)/(\lambda V)^i$ for upper bounds on $\mathbb E x^i$. The $v$ and $y$ blocks are independent at each fixed axis/longitudinal coordinate in **this comparison Gaussian**. Use the bounds $Y_0=1$, $Y_2=T$, $Y_3=4000T$ on $\mathbb E\|y\|^j$ for $j=0,2,3$. For the mixed local clover moments set
$$
 L_0=\frac9{4\lambda},\quad
 L_2=L_0(T+2/h),\quad
 L_3=4000L_2 .
$$
These bound $\mathbb E[\|L_Ey\|^2\|y\|^j]$ for $j=0,2,3$. The even moments follow by Wick:
$$
 \mathbb E\|L_Ey\|^2\|y\|^2\le L_0(T+2/h),\qquad
 \mathbb E\|L_Ey\|^2\|y\|^4\le L_0(T+2/h)(T+4/h).
$$
For instance, for standard normal $z$, $\|L_Ey\|^2=z^TAz$ with $A=C^{1/2}L_E^*L_EC^{1/2}$, $y=C^{1/2}z$, and $\operatorname{Tr}A\le L_0$. The next joint term is exactly $\operatorname{Tr}A[(\operatorname{Tr}C)^2+2\operatorname{Tr}C^2]+4\operatorname{Tr}(AC)\operatorname{Tr}C+8\operatorname{Tr}(AC^2)$, giving the bound above via $C\preceq I/h$. Cauchy–Schwarz gives the odd moments because $T+4/h<4000^2$. For each $j=0,2,3$,
$$
 \mathbb E[x^i\|y\|^j\mathcal W_E]
 \le W_{ij}=2u_i L_j+(8u_{i+1}+\tfrac23u_{i+2})Y_j .
$$

## Resulting absolute action-swap price

The actual action difference envelope is $(V/3)r^2x+(V/6)q^2x^2+24r\|y\|^2+8g\|y\|^3$. Use $|e^{-s}-e^{-t}|\le |s-t|\exp[-\min(s,t)]$ and the pinned $\min(s,t)\ge\lambda E_0$. The exact four radial bounds for the factors $r^2,q^2,r,g$ against $dr/r$ are $r_*^2/2,1/4,r_*,r_*^2/4$. Extending the Gaussian majorant to the whole $v,y$ space gives the following unlogged numerical price per same-axis/same-$u$ leading Gaussian mass:
$$
 \mathcal A_E\le \frac43\left[
 \frac{Vr_*^2}{6}W_{10}
 +\frac{V}{24}W_{20}
 +24r_*W_{02}+2r_*^2W_{03}\right]
 <\frac{11}{2000}.
$$
Therefore the absolute scaled $\tau_1$ numerator swap, **before** the signed physical denominator and before any change of Haar density, costs at most $252N^{13/2}P_m(\xi)\mathcal A_E$ per $g^{9V-3}$ and same-$u$ leading Gaussian mass times the chosen Haar/angle envelope. This includes both original shifted currents, with their signs replaced by absolute magnitudes only for the error estimate. It is additive, not a percent bound on signed $\tau_1$.

For the other five channels and mixed probes use the full six-plane bound $L_0=18/(4\lambda)$, keeping the same independent moment formulas. The rational price is $<11/1000$. Replace the trace prefactor by $84\sqrt{p_s p_o}\,N^{q_i+3/2}P_m(\xi)$ with $p_s,p_o$ the original plane counts and $q_i=4$ or $5$. The local-rank majorant works without requiring the chosen mixed probe to have a nonzero signed mean.

**Remaining calibration.** To compare to an actual signed leading channel at a specified $g$, one needs its exact same-convention projected Gaussian coefficient under the full angular/longitudinal integration (both shifted sinks included), an actual lower bound for the signed common thermal denominator, and the errors from the action-free source replacement, chart-domain omissions and Haar variation. The leading radial log is not included in the price. The absolute price alone does not establish a source margin or a sign; in channels whose signed leading coefficient vanishes no relative claim is possible. No cutoff-uniform result follows.

Run the companion exact-rational moment fixture; it checks the original finite lattice shell bound, thermal dimension and both numerical prices.
