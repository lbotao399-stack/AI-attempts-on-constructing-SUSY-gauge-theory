# Independent review of observations of powered October temporal cycles

Issue 149, Wilson–Majorana B08.3.4. OpenAI Codex, independent calculation for Li Botao. Base commit `a92c586a1bd5bb752fa0de3ff7bf5ccd915d6a14`, [proof](observed_powered_temporal_cycles.md) blob `8105dfb1c6b3055bdb4ad9f5d31dc4a6581862dd`, [checker](check_powered_cycle_observations.py) blob `8bf1b049acb9e03115c1294f2ec5fb3038ba5601`.

**Haar projection.** Write $w=\cos(h\theta)=\cos\alpha$ for the observed half trace, $h\ge3$. The character $\chi_j$ of dimension $j$ has circle Fourier coefficients $c_j(r)=1$ for $|r|<j$ and $r\equiv j-1\bmod2$, zero otherwise. The normalized SU(2) Haar angle has even-extension weight $2\sin^2\theta=1-\cos(2\theta)$ against normalized circle length. Its pushforward under $\cos(h\theta)$ is arcsine, since $h$ divides neither of the two frequencies $+2,-2$. Testing the conditional character against $\cos(m\alpha)$, for $m\ge0$, gives exactly
$$
 2\mathbb E_{\rm Haar}[\chi_j(\theta)\cos(mh\theta)]
 =2c_j(mh)-c_j(mh-2)-c_j(mh+2)
 =(1+\mathbf1_{m=0})
    [\mathbf1_{mh=j-1}-\mathbf1_{mh=j+1}].
$$
The squared norm of $\cos(m\alpha)$ is $(1+\mathbf1_{m=0})/2$ in the arcsine law. These identities recover the entire character in (1), including its constant term at $j=1$. At $w=\pm1$ this selects its continuous density relative to arcsine measure. The last-step character $j\chi_j(TP^{-1})$ averages over class conjugation to $\chi_j(T)\overline{\chi_j(P)}$ at predicted product $P$, with no remaining dimension factor. Its $h-1$ coefficient is $-w(I_{h-1}/I_1)^n$ for nonzero stiffness $z$, where $I_j=I_j(z)$. At $w=0$ the $2h-1$ coefficient is $+(I_{2h-1}/I_1)^n$. [Last-step convolution](observed_temporal_holonomies.md)

**Center averaging.** For odd $h$, $\chi_j(-P)=(-1)^{j-1}\chi_j(P)$ and a mode $j=mh\pm1$ has parity $(-1)^m$ under this twist. The [October seam transformation](observed_temporal_center_twist.md) acts simultaneously on all predicted products in a given history and independently on the two histories. For $k=n^3$ cycles let $D_d$ be the one-cycle character tail in (2) of the proof. Under the center average each singleton starts at $2h-1$. The contribution of subsets of size at least two is bounded by $\sum_{s=2}^k\binom ksD_{h-1}^s\le(kD_{h-1})^2 e^{kD_{h-1}}/2$. This verifies (3) for every assignment, with the original two signed marks.

There is an additional gain when at most one observed value on each history is nonzero. A cycle with $w=0$ kills every odd $m$ since $\cos(m\pi/2)=0$, so its whole likelihood is center-even and starts at dimension $2h-1$ above the constant. The center average can therefore be taken on the sole remaining cycle, where it removes all odd $m$ as well. Every factor of the resulting product differs from one by at most $D_{2h-1}$. Its one-history error is bounded by
$$
 (1+D_{2h-1})^k-1 .
 \tag{1}
$$
When every $w=0$, (1) holds for every $h\ge3$ directly from the projection.

**Physical Gram normalization.** At $m=1/2592$ let $M=\log(1+m)$ and take $t=N/3$, $g^2=4/\beta=K/\log N$, $\ell=\lfloor\beta^p\rfloor$, $0<p<1/72$. For each history take $n\ge\gamma N$, $z\le C\beta$, $h/\sqrt{\beta/\ell}\to a>0$. With $A_d$ the consecutive inverse-hyperbolic-sine sum in (2) of the proof,
$$
 \ell A_{h-1}(C\beta)\longrightarrow a^2/(2C),\qquad
 \ell A_{2h-1}(C\beta)\longrightarrow 2a^2/C.
$$
Indeed the linear sum through $d-1$ is $(d^2-1)/(2C\beta)$ and the cubic error is $O(d^4/\beta^3)$. The geometric tail prefactors have logarithm $O(\log N)$. Thus (3) has upper log rate $-\gamma a^2/C$ at speed $N/\ell$, and the special case (1) has upper rate $-2\gamma a^2/C$.

Let $\lambda$ be the smaller of the two least spin-Gram eigenvalues at $t$. The [absolute two-history estimate](observed_temporal_center_twist.md) in vacuum units divided by $\lambda^2$ is bounded by
$$
 \frac{C_m g^4 e^{-2Mt}}
 {c_m^2 g^4 e^{-2Mt}\ell^{-12}160^{-2(t-\ell)/\ell}}
       =\frac{C_m}{c_m^2}\ell^{12}160^{2(t-\ell)/\ell}.
$$
Its upper log rate is $2\log(160)/3$. The raw positive vacuum-product relative error is at most the two-history likelihood error $\delta$. Normalizing costs $2\delta/(1-\delta)$ in the same absolute units. The proof's strict condition $\gamma a^2/C>2\log(160)/3$ therefore gives $o(\lambda^2)$ error. For (1) the sufficient strict condition is $2\gamma a^2/C>2\log(160)/3$. At fixed noncontact triples on the indicated running-mass strips the cost in unrestricted signed units is $C_u\beta$. For $n\ge d\beta\log\beta$ the generic double-factor term requires $dh(h-2)/(2C)>7/2$, and the singleton term requires $2dh(h-1)/C>4$. The first implies the second for all odd $h\ge3$. In (1) only the second condition remains. Thus $d>2C/[h(h-1)]$ preserves both physical signs there. Physical separation $N/3$ still requires an unrestricted sign margin. [Least Gram bound](positive_mass_ribbon_window.md) · [Entropy window](positive_mass_curl_entropy.md)

**Finite rational checks.** I ran `python3 -I -B check_powered_cycle_observations.py`, which passed its 6,720 Newton-sum projections, including both endpoints. Independently I evaluated the dual Fourier identity above using integer Laurent coefficients for $3\le h\le32$, $1\le j\le8h$, $0\le m\le9$, giving 42,000 exact matches.

For $n=4$, $z=91/25$ take $r=[91/(50(d+1))]^4$ and bound the absolute one-cycle character tail directly by
$$
 L_d=\left[\frac{(91/50)^{d-1}}{d!}\right]^4
          \left[\frac d{1-r}+\frac r{(1-r)^2}\right].
$$
The positive Bessel series bounds each coefficient ratio termwise before summing. Put $x=64L_{h-1}$, $y=64L_{2h-1}$, and $E=y+x^2/[2(1-x)]$. With two independent histories, rational upper bounds for the errors are $2x/(1-2x)$ before averaging, $2E+E^2$ for the general center average, and $2y/(1-2y)$ under (1). All denominators are positive. Exact fraction comparison gave the following $b$ with two-history error strictly below $2^{-b}$.

| $h$ | Full likelihood | Center-averaged likelihood | At most one nonzero observation per history |
|---:|---:|---:|---:|
| 7 | 11 | 24 | 77 |
| 9 | 27 | 56 | 126 |
| 13 | 66 | 135 | 240 |
