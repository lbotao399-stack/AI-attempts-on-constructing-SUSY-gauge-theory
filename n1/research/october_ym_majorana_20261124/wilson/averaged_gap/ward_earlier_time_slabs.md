# Ward products at the physical cut from an earlier time interval

Issue 149, Wilson–Majorana B08.3. Li Botao and OpenAI Codex, input `e131db62866d97523afe831dbfd871a19accf792`. Use $m=1/2592$, $M=\log(1+m)$ and $g^2=4/\beta=K/\log N$ at $t=N/3$. Fix $0<p<1/66$, $\ell=\lfloor\beta^p\rfloor$, and choose degree $d=\lceil4N/\ell\rceil$. With $h=\lfloor N/[100(d+1)]\rfloor$, sample the integers
$$
 u_i=t-(d+1+i)h,\qquad 0\le i\le d .
$$
Eventually $h\ge1$, $d=o(N)$, and the nearest and farthest sampled gaps are separated from $t$ by fractions tending to $1/100$ and $1/50$ of the period. Use full and real electric–full correlations in both spins, with their original signed vacuum normalization. If each sampled value multiplied by $e^{Mu_i}/g^2$ has absolute error at most $e^{-20N/\ell}$, then both Ward products at $t$ are recovered with errors tending to zero exponentially at speed $N/\ell$, in units of $Z_N^2\lambda^2$. Here $\lambda$ is the smaller least eigenvalue of the two physical Gram matrices at $t$.

**Interpolation.** In the thermal spectral representation of a tilted row at $t$, use the signed transition energy $E$. Translating time by $v$ multiplies its measure by $e^{-v(E-M)}$. Normalize the measure by the same $e^{Mt}/g^2$ and write its total variation as $|d\mu|$. At $R=\lfloor N/7\rfloor$ the original massive two-sheet estimate at $t-R,t+R$ implies
$$
 \int e^{R|E-M|}\,|d\mu|\le C_m .
$$
For a diagonal row use positivity and bound the exponential by the sum of its two signed exponentials. For the real mixed row use Cauchy–Schwarz for the electric and full spectral columns at each of the two shifted cuts. This retains both temporal orientations of the original measure. The [full-cut transfer representation](ward_polarization_projection.md) and [physical sheet bound][sheet] supply all rows.

For each of $t+j$, $j=-1,0,1$, interpolate the tilted readings by the degree-$d$ Lagrange polynomial through the same $d+1$ integers. Set $D=2(d+1)h+1$. The real interpolation remainder for a single exponential is at most
$$
 \frac{D^{d+1}}{(d+1)!}|E-M|^{d+1}e^{D|E-M|}.
$$
The exponential series at $(R-D)|E-M|$ bounds its integral by $C_m[D/(R-D)]^{d+1}$. The ratio tends to $7/43<1/5$. At each target the sum of absolute interpolation weights is bounded by
$$
 \sum_{\substack{0\le i\le d\\\mathrm{time\ nodes}}}
 \frac{D^d}{h^d i!(d-i)!}
 \le \frac{[2(2d+3)]^d}{d!}\le 32^d .
$$
Indeed $d!\ge(d/e)^d$ and $10e<32$. Undo the tilt separately at each of $t-1,t,t+1$, then take the centered differences and the two [original products (1)](ward_polarization_projection.md). All tilted exact rows are uniformly bounded at these three cuts. The tilted interpolation errors are bounded by $C_m5^{-d}+32^d e^{-20N/\ell}$ and tend to zero. Telescoping the two-factor products therefore costs $C_mg^4e^{-2Mt}$ times that error in squared-vacuum units. The [fourth-moment window](positive_mass_ribbon_fourth_moment.md) and its [Gram floor (4)](positive_mass_ribbon_window.md) give
$$
 \lambda\ge c_mg^2\ell^{-6} e^{-Mt}160^{-(t-\ell)/\ell}.
$$
Consequently the upper logarithmic error rate at speed $N/\ell$, for either product in the stated units, is at most
$$
 \frac23\log160+\max\{-4\log5,\ 4\log32-20\}<0.
$$
No electric or full-current reading at a later gap enters the interpolant. The earlier [Chebyshev reconstruction][short] uses centered Ward rows on a stride grid. Here the observable inputs are the unshifted single-history rows at the displayed nodes. Their signed values to the specified precision are still needed to decide the physical fit. [Independent AI review](ward_polarization_projection_review.md)

[sheet]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_endpoint_slice_shift.md
[short]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/short_time_reconstruction.md
