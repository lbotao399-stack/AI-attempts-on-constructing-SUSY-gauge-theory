# Full four-dimensional vacuum Pfaffian at the two Ward endpoints

Use the four eight-sweep fields in the [endpoint replay](README.md). The spatial certificates give positive vacuum orientation at both masses. Write $H=D_m^\dagger D_m$ and $n=12N^4$ for its dimension. Then $\log P_m=\operatorname{Tr}\log H/4$ in the original normalized Berezin measure, and $\operatorname{Tr}H/n=\mu=(4+m)^2+4$. In the second identity the eight neighboring sites are distinct at every period used here, each directional hopping term is unitary, and distinct-axis cross terms cannot close in two steps.

The full-matrix [Lanczos implementation](sea_trace.hpp) applies $D_m^\dagger D_m$ using the two $\gamma_5$ swaps. A probe has entries in $\{1,-1,i,-i\}$, generated from its stored seed, and is divided by $\sqrt n$ before the recurrence. For its unnormalized vector $v$ the scalar estimated is

$$
 \tfrac14 v^\dagger\bigl[\log H-(H-\mu I)/\mu\bigr]v .
$$

For independent uniform phases the expected value is $\log P_m$. The subtraction uses the exact first trace. Gauss quadrature for the log gives the upper rule and Gauss–Radau with a left endpoint below the spectrum gives the lower rule for the *same* projection in exact arithmetic. The left endpoint uses $(g+m)^2/4$, where the recorded spatial bound $g$ is rounded down. At finite precision the numerical solver acts on the raw stored quaternions. The [outward-rounded Ward intervals](certify.md) use normalized quaternions. No floating-point enclosure for the sea quadrature recurrence is asserted. [Direct thermal-matrix test](check_sea.py) · [Independent review](sea_review.md)

Each of four noise streams per field supplies the first 16 probes with both masses complete. The archive contains $4\cdot64\cdot2=512$ full period-36 or period-39 projections of degree 96. The table rounds the two endpoints of the **empirical mean quadrature differences** outward to integers. These bounds describe the stored numerical projections. Sampling uncertainty is additional.

| $N$ | Difference in $\log P_m$ | Numerical range |
|---:|---|---:|
| 36 | Cold minus hot, $m=+1/2592$ | $[10942,10945]$ |
| 36 | Cold minus hot, $m=-1/2592$ | $[10960,10962]$ |
| 39 | Cold minus hot, $m=+1/2592$ | $[15067,15070]$ |
| 39 | Cold minus hot, $m=-1/2592$ | $[15090,15094]$ |
| 36 | Negative minus positive mass, same cold field | $[-1854,-1850]$ |
| 36 | Negative minus positive mass, same hot field | $[-1870,-1869]$ |
| 39 | Negative minus positive mass, same cold field | $[-2553,-2548]$ |
| 39 | Negative minus positive mass, same hot field | $[-2575,-2574]$ |

The one-link conditional Pfaffian ratios on these fields all lie near one in the numerical cubature. The complete four-dimensional log weights differ by thousands across the two starts. Exponentiating a finite-probe log estimate does not give an unbiased gauge weight. The hot and cold initializations are at eight sweeps, with neither equilibration nor overlap with the dynamical sea established. [Saved recurrences](sea_probes.xz) · [Balanced replay](replay_sea.py)

### Independent-phase uncertainty in ideal arithmetic

For the trace-centered variance calculation define $f(x)=\log(x/\mu)+1-x/\mu$. Removing $\log\mu$ is a constant change inside the variance, since every probe has the same norm. For independent uniform fourth roots of unity,

$$
 \operatorname{Var}\bigl(v^\dagger f(H)v\bigr)
 =\sum_{i\ne j\ \mathrm{off\ diagonal\ entries}}|f(H)_{ij}|^2
 \le \operatorname{Tr}(f(H)+I)^2 .
$$

The [covariant heat-trace bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/mass_root/physical_low_rank.md) bounds the fraction of singular amplitudes at most $u$ by $\min(1,e[N^{-1}+\sqrt{\pi(u+1/2592)/8}]^4)$ at either endpoint. For the positive endpoint the same min–max proof uses $\operatorname{Re}D_0\le u-m\le u+1/2592$ on that singular subspace. On the present fields every amplitude exceeds $2^{-10}$ and is at most $8+1/2592$. For amplitudes from one to this upper limit, $|f(s^2)+1|\le11/10$ by monotonicity on either side of $\sqrt\mu$. On $s\ge2^{-j}$ the corresponding bound is $c_j=11/10+7j/5$ for $0\le j\le10$, since $2\log2<7/5$. Partitioning into these dyadic ranges gives the following finite upper bound:

$$
 \frac{\operatorname{Tr}(f(H)+I)^2}{n}
 \le c_0^2+\sum_{j=0}^{9}(c_{j+1}^2-c_j^2)
 \min\!\left(1,\frac{11}{4}\left[\frac1{36}
       +\sqrt{\frac{22(2^{-j}+1/2592)}{56}}\right]^4\right)<6 .
$$

The last inequality is replayed using rational arithmetic and integer upper bounds for the ten square roots. For $s$ independent ideal probes on each of two fields, independent across fields, the variance of their difference of mean estimates of $\log P_m$ is at most $3n/(4s)$. For all four cold-minus-hot differences simultaneously, Chebyshev's inequality and the union bound give an ideal sampling error at most $\sqrt{300n/s}$ for each with probability at least $99/100$. With $s=64$ the upward-rounded radii are 9720 and 11408 respectively. The same probes may be reused across the two endpoint masses. This probability calculation assumes exact projections and independent random phases. The archived pseudorandom, binary64 records furnish the separate numerical diagnostics above.
