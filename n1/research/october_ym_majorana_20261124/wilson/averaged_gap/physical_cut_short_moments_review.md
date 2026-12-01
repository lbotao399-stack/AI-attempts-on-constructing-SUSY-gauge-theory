# Independent check of the short-time reconstruction

Issue 149, B08.3. Li Botao, human operator. OpenAI Codex, independent calculation, on `59fe687ba2e730bd4742da2fcfe4ff9501881384`. I checked the [Chebyshev certificate](physical_cut_short_moments.md) in each Hermitian quadratic form. The lag-three measure is positive on both thermal orientations. In the variable $x=e^{M-E}$ its two bounded comparison moments have degrees zero and $b=\lfloor N/2\rfloor-5$. At $x\ge1$ the omitted Chebyshev coefficients are nonnegative and their consecutive ratios between degrees $k$ and $b$ decrease. The upper and lower matrix inequalities in (1) follow on integrating the scalar bounds separately for $0\le x\le1$ and $x\ge1$.

A direct alternative to (2) comes from $I(s)=(1+s)\log(1+s)+(1-s)\log(1-s)$. For $1\le j\le k<b$, the fair-binomial coefficient satisfies
$$
 (2k+1)^{-1}e^{-kI(j/k)}\le 4^{-k}{2k\choose k-j}\le e^{-kI(j/k)} .
$$
Choose the binomial success probability $(k-j)/(2k)$ and bound the mass at its mean between $1/(2k+1)$ and one; use continuity at $j=k$. The power series of $I$ is $s^2+\sum_{n\ge2\ {\rm Taylor\ orders}}s^{2n}/[n(2n-1)]$. Each term contributes nonnegatively to $kI(j/k)-bI(j/b)$, giving the lower bound $j^2(1/k-1/b)$. Thus the published polynomial error bounds also hold with denominators $k,b$ in place of $k+1/2,b+1/2$. For $k/N\to1/3$, $b/N\to1/2$, the two exponents in the tail and ratio bounds have constants three and one in units $d^2/N$. The coefficients of $T_j(2x-1)$ alternate, so summing their absolute values gives $T_j(3)<6^j$ for $j\ge1$. This verifies the stated short-moment precision loss and both rates in the physical vacuum units of (3) and (4). I ran the [rational replay](check_physical_cut_short_moments.py): 3,230 polynomial inequalities, 40 enclosed fits, eight resolved signs with all three long lags withheld.

**Relative error for the complete projected currents.** At $m=1/2592$ let $p_\sigma(u)$ be the full projected norm in direction $(1,1)$ at temporal spin $\sigma$. For $\ell=\lfloor\beta^p\rfloor$, $0<p<1/48$, the [short-time estimate](positive_mass_curl_entropy.md) and the [free threshold weights][threshold] give $u^4e^{Mu}p_\sigma(u)/g^2\to c_{m,\sigma}>0$ at $u=\ell,2\ell$. The leading term in the free full norm is its dominant diagonal; its mixed and suppressed entries have one and two further powers of $u^{-1}$. Thus
$$
 \frac{e^{2M\ell}p_\sigma(2\ell)}{e^{M\ell}p_\sigma(\ell)}\to\frac1{16}.
$$
The logarithm of $e^{Mu}p_\sigma(u)$ is convex by the positive folded spectral measure. For $t=N/3\ge2\ell$ the secant slope from $\ell$ to $t$ is at least the one from $\ell$ to $2\ell$. Hence for both spins at large $N$
$$
 p_\sigma(t)\ge c_m g^2\ell^{-4}e^{-Mt}32^{-(t-\ell)/\ell}.
$$
The degree $d=\lceil3N/\sqrt\ell\rceil$ gives the same absolute error from the Chebyshev bound as in the certificate and bilinear telescoping of the physical rows. Division by these full projected norms gives
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}\frac\ell N
 \log\frac{|P-\widetilde P|+|\widehat\delta-\widetilde\delta|}
               {Z_N^2 p_+(t)p_-(t)}
 \le -9+\tfrac23\log32 .
$$
For $p$ arbitrarily close to $1/48$ from below this upper degree approaches the power $N/\beta^{1/96}$ in the [matched short-time obstruction](short_lag_spin_twins.md). Which side of zero the original two signed products occupy still requires the integrated matrix values.

[threshold]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_threshold_weights.md
