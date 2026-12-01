# The running-mass physical spin squares and their compact reference

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex calculation on `113e0a622d0980eb6483289a76f04b61f074ad02`. Use $g^2=4/\beta=K_0/\log N$ at fixed $K_0>0$, the original thermal spin seams and $t=N/3$. Write $p_\sigma(s)$ for the signed-vacuum-normalized full square at gap $s$ in temporal spin $\sigma$. Its compact reference $p_{\sigma,0}(s)$ is the fixed-period weak-coupling limit in divided-clover units, evaluated at the same bare mass. Integrating each normalized October transition with final mark one preserves every unrestricted fine reading. [Marked push identity](../../october/OctoberMarkedPushIntegral.lean)

Take $m=h/\beta$ with fixed real $h$. On every $3\mid N$ with $h>-77/100$ use the [four-axis estimate][stars] with coefficient $77/100$. On the subfamily $3\mid N$ admitting a tiling by congruent Neumann cubes of one integer side $L$ with $\sqrt\beta\le L\le2\sqrt\beta$ and $N/L$ an even integer, take $-b_{\rm pole}<h\le0$ and use instead the [subpole cofactor estimate][subpole] with its computed $b_{\rm pole}$. In the following formulas $u_0$ is the coefficient of the applicable estimate. At the required physical cut one has
$$
 \limsup_{N\to\infty}\frac{\beta}{N}
 \log\frac{p_\sigma(t)}{g^2p_{\sigma,0}(t)}
 \le-\frac{u_0+h-|h|}{3}.                                               \tag{1}
$$
For $3\le s=O(N/\beta)$ the physical single-step decay obeys
$$
 \liminf_{N\to\infty}\beta\log\frac{p_\sigma(s)}{p_\sigma(s+1)}
 \ge u_0+h.
                                                                            \tag{2}
$$
If also $s/\beta\to\infty$, the analogous relative bound is
$$
 \liminf_{N\to\infty}\beta\log
 \frac{p_{\sigma,0}(s+1)p_\sigma(s)}
      {p_{\sigma,0}(s)p_\sigma(s+1)}
 \ge u_0+h-|h| .                                                         \tag{3}
$$

**Uniform compact dispersion.** Let $M_N=|\log(1+m)|$. Uniformly throughout the original cap $|m|\le1/2592$, at all sufficiently large integers $s\le N/2$,
$$
 c\,s^{-4}e^{-M_N s}\le p_{\sigma,0}(s)\le C\,s^{-4}e^{-M_N s}.           \tag{4}
$$
In the [original Fourier formula][formula] write $w_i=1-\cos k_i$ for a spatial momentum component and $w=\sum_{i\;\mathrm{spatial\ axes}}w_i$. Its fermion dispersion gives exactly
$$
 2(1+m+w)(\cosh\omega_f-\cosh M_N)
 =\left(2+2m-\frac{m^2}{1+m}\right)w
    +2\sum_{i<j\;\mathrm{spatial\ axis\ pairs}} w_iw_j .                 \tag{5}
$$
Indeed $\sin^2 k_i=2w_i-w_i^2$. The parenthesis is bounded between one and three throughout the cap, and $0\le w\le6$. Thus the left difference of hyperbolic cosines lies between fixed positive multiples of $w$. In particular $\omega_f\ge M_N$, $\sinh\omega_f\ge c\sqrt w$, and $\omega_f\le M_N+C\sqrt w$. For the last bound use $\cosh(M_N+C\sqrt w)-\cosh M_N\ge C^2w/2$. The boson dispersion is $\cosh\omega_b=1+w$, so $\sinh\omega_b/\sinh\omega_f$ is uniformly bounded on all nonzero grid momenta, including as $m$ passes through zero.

In each spin the two clover strengths $E,B$ are at most $C|\boldsymbol k|^2$, the scalar pole factor has modulus at most one, and all image magnitudes in the full square are bounded by a constant times $e^{-s(\omega_b+\omega_f)}$ for $s\le N/2$. Centering $\boldsymbol k$ in the Brillouin cube gives $\omega_b\ge c|\boldsymbol k|$. The nonzero modes have $N\omega_b\ge c>0$. Each summand therefore costs at most $C N^{-3}|\boldsymbol k|e^{-M_Ns-cs|\boldsymbol k|}$. A shell of integer momenta of maximum component magnitude $j$ contains at most $Cj^2$ points. Summing $C N^{-4}e^{-M_N s}\sum_{j\ge1\;\mathrm{shells}}j^3e^{-csj/N}$ gives the upper bound in (4). The two zero-mode thermal weights divided by $1+(1+m)^N$ are each at most $C e^{-M_Ns}$ on this half-period for both signs of $m$, so the compact harmonic term costs at most $C N^{-4}e^{-M_Ns}$.

For the lower bound retain just the cube of grid labels with every component between $\lceil N/s\rceil$ and $2\lceil N/s\rceil-1$. For large $s$ it lies in the small-momentum region and contains at least $(N/s)^3$ modes with $c/s\le|\boldsymbol k|\le C/s$. The full numerator is at least $2 B x$ in the notation of the [two spin traces](reflected_compact_endpoint_certificate.md), since $E\ge B$, $x\ge|az|$ and the mixed contribution is nonnegative. The original $B$ is at least $c|\boldsymbol k|^2$ on this cube. Keeping the forward thermal images and applying (5) gives at least $c N^{-3}|\boldsymbol k|e^{-M_Ns}$ per mode. Positive remaining modes and the compact harmonic contribution preserve this lower bound on summation. All constants in (4) are independent of the bare mass in the cap.

**Physical comparison.** At $t=N/3$ the absolute physical cofactor estimate gives $\limsup_N(\beta/t)\log p_\sigma(t)\le-(u_0+h)$. For the four-axis estimate use $\beta\log(1+h/\beta)\to h$ in the [signed row rate][signed]. On the even-box family use $b=-h$ in [the seam-resolved bound][subpole]. Both include the spatial sum, all clover planes and the original vacuum. Equation (4) at $t$, with $\beta M_N\to|h|$ and $(\beta/N)\log(N^4/g^2)\to0$, now proves (1).

For any $\epsilon>0$ the [physical spin band][band] at a fixed disjoint gap $l$ contains a positive amount $c_\epsilon g^2$ of the full source with transition energy in $(0,\epsilon)$. The [all-period theorem][angular] gives this band on the four-axis domain as well. Consequently for $l\le s\le t$,
$$
 p_\sigma(s)\ge c_\epsilon g^2 e^{-\epsilon(s-l)}.
$$
For $s\le A N/\beta$ with $A$ fixed, first take the cutoff limit, then send $\epsilon$ to zero. This gives $\liminf_N(\beta/N)\log p_\sigma(s)\ge0$. The finitely many smaller separated lags also have strictly positive divided-clover limits. Log convexity of the exact thermal spin square gives
$$
 \log\frac{p_\sigma(s)}{p_\sigma(s+1)}
 \ge\frac{\log p_\sigma(s)-\log p_\sigma(t)}{t-s}.
$$
The two established bounds and $s/t\to0$ prove (2). The compact square inherits log convexity by its fixed-period limit. Comparing its backward secant at $\lfloor s/2\rfloor,s$ using (4) gives $\log[p_{\sigma,0}(s)/p_{\sigma,0}(s+1)]\le M_N+C/s$. Subtracting this estimate gives (3).

At $h=12/25$ the relative coefficient in (3) is $77/100$ on every admissible period. At $h=-12/25$ on the even-box family it exceeds $16457112/10^7$, using the [rational enclosure][pole] $b_{\rm pole}>26057112/10^7$. In either case choose any fixed positive $c<u_0+h-|h|$. For every sequence $s/\beta\to\infty$ with $s=O(N/\beta)$, summing (3) at the consecutive lags from $s$ through $2s-1$ gives, eventually,
$$
 \frac{p_\sigma(2s)p_{\sigma,0}(s)}
      {p_\sigma(s)p_{\sigma,0}(2s)}
 \le e^{-cs/\beta}.
$$
Uniformity on that interval follows since any violating lag sequence still meets the hypotheses of (3). In particular $s=\lceil\beta\log\log\beta\rceil$ already precludes a common multiplicative compact-reference calibration of these two gaps within fixed positive factors. Equation (1) quantifies the mismatch at the physical cut itself. The signed fit still depends on the electric–full overlap separately in each spin.

[formula]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_physical/determinant/all_period_reference_determinant.md
[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/subpole_winding.md
[stars]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[signed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
[band]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
[pole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/one_loop_mass.md
