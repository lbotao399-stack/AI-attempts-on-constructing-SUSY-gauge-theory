# Vacuum double ratio, mass quadrature and paired trace probes

Independent AI review by OpenAI Codex for Issue #149, input `ac355291ea965b011bb5c86a7747b83a3b0e8239`. The [common-prior test](../physical_period/running_mixture.md) compares the hot-minus-cold change in log vacuum with the logarithm of the critical posterior odds ratio. The two period-45 test masses are $\pm a$, where $a=3/(25\log45)$. The massless Wilson matrix $D_0$ has dimension $12\cdot45^4=49207500$. All 45 origins gave the following identical massless accretivity floors within their respective starts.

| Start | Certified floor $g$ of $\operatorname{Re}D_0$ |
|---|---|
| Cold | $8119645981009509/144115188075855872$ |
| Hot | $2134646849745715/36028797018963968$ |

I checked both [origin zero](../physical_period/ward_running_pilot.xz) and the [remaining origins](../physical_period/ward_running_orbit.xz). The archive's logarithm enclosure gives $31523677321<10^{12}a<31523677322$. In particular $g>a$ at both starts. Positive orientation and $D_m=D_0+mI$ yield

$$
\log\frac{\operatorname{Pf}(CD_a)}{\operatorname{Pf}(CD_{-a})}
=\frac12\int_{-a}^a\operatorname{Tr}D_m^{-1}\,dm
=a\int_{-1}^1\operatorname{Tr}(D_0+axI)^{-1}\,\frac{dx}{2}.
$$

**Gauss–Legendre remainder.** For the probability measure $dx/2$, the quadrature weights sum to one. By symmetry we can use $z-x$ with $z=\lambda/a$. For the usual $k$th Legendre polynomial $P_k$ normalized by $P_k(1)=1$, the polynomial $[P_k(z)^2-P_k(x)^2]/(z-x)$ has degree $2k-1$ in $x$. Exactness of the Gauss rule on it and $P_k(x_i)=0$ at each node give the Cauchy-transform remainder $P_k(z)^{-2}\int P_k(x)^2(z-x)^{-1}dx/2$. The squared polynomial norm is $1/(2k+1)$.

The same remainder holds for the matrix argument $D_0/a$ because the polynomial and resolvent commute. For $r=g/a>1$, every root $x_i$ gives $\|(D_0/a-x_iI)^{-1}\|\le(r-x_i)^{-1}$. Factoring $P_k$ gives $\|P_k(D_0/a)^{-1}\|\le1/P_k(r)$. The operator-norm error therefore has upper bound $1/[(r-1)(2k+1)P_k(r)^2]$, and the absolute trace error costs at most the dimension times that bound. This argument includes nonnormal matrices. With rational upper bounds for $a$ and the three-term Legendre recurrence, the **sum** of the two anchor trace errors obeys

| Nodes per start | Upper bound on absolute error |
|---:|---:|
| 12 | $476865/10^{10}$ |
| 14 | $403407/10^{12}$ |
| 16 | $343419/10^{14}$ |

**Tube and mark.** On a tube of link chord $2^{-70}$, the [source operator perturbation](../physical_period/wide_mass_root.md) has norm at most $e=8\cdot2^{-70}$. The resolvent identity bounds the log mass-change error for a single start by the dimension times $ae/[(g-a)(g-a-e)]$. Summing gives less than $31/10^{12}$. Keeping the shift in both resolvents and integrating the bound $e/(g+m-e)^2$ instead gives the smaller combined bound $9/10^{12}$. Translations and gauge transformations preserve the anchor log mass change. The marked vacuum ratio between masses is the average of the pointwise Pfaffian ratio in the marked negative-mass vacuum. This proves the same bounds for any mass-independent nonnegative mark with finite nonzero tube mass at both starts, including a pulled-back October observation. The [push and mark declarations](../OctoberVacuumOdds.lean) give the positive-integral comparison. The sharper log-error bounds on the cold and hot starts are $483/10^{14}$ and $418/10^{14}$, respectively. An event and its complement have average mass-change factors within an odds ratio $e^{2\epsilon}$ for a start with log error $\epsilon$. The maximum event probability change is $\tanh(\epsilon/2)<\epsilon/2$, including after the same nonnegative conditioning. A mark that biases origins can change the **Ward-row** thresholds, which must then be checked for that mark.

**Decision margins.** Adding both tube errors leaves the 14-node deterministic error below $404/10^9$. Applying the exact atanh series to the [independent odds bracket](two_mass_ward_response_scope.md) gives $-2475030264/10^{10}<\log(r_+/r_-)<-2469200336/10^{10}$. Thus a quadrature value at least $-2469196/10^7$ entails a prior with $P(-a)<0<P(a)$. A value at most $-2475035/10^7$ gives the reverse orientation. Both tests require a trace evaluation accurate enough to retain the stated inequality. They imply the slightly more conservative [source thresholds](../physical_period/vacuum_odds_quadrature.md).

**Variance.** For the older archive the sampled scalar with the control term restored is a quadratic form in $[\log H_a-\log H_{-a}]/4$, where $H_m=D_m^\dagger D_m$. Its trace equals the Pfaffian log mass change; it need not have the same individual probe values as quadrature of the nonsymmetric Wilson resolvent. The divided differences of the logarithm satisfy $|(\log x-\log y)/(x-y)|\le1/\sqrt{xy}$ for $x,y>0$, including equality at $x=y$. In an eigenbasis of $H_m$ this bounds the Hilbert–Schmidt norm of $\partial_m\log H_m$ by $\|H_m^{-1/2}(D_m+D_m^\dagger)H_m^{-1/2}\|_{\rm HS}\le2\|D_m^{-1}\|_{\rm HS}$, by the polar decomposition of $D_m$.

Write $W=\operatorname{Re}D_0\ge gI$. For any positive shift $s\ge a$, $W+mI\ge\frac{g+m}{g+s}(W+sI)$. Factoring $D_m$ on both sides by $(W+mI)^{1/2}$ leaves a matrix whose inverse is a contraction. Schatten Hölder, eigenvalue monotonicity, and the covariant heat-trace bound against the periodic scalar Wilson half-Laplacian give

$$
\left\|\frac{\log H_a-\log H_{-a}}4\right\|_{\rm HS}^2
\le 12\big[(g+s)\operatorname{atanh}(a/g)\big]^2
\sum_{k\;{\rm periodic\ momenta}}\left[s+\sum_{i=1}^4(1-\cos k_i)\right]^{-2}.
$$

Here heat domination follows termwise from the unitary-transport random-walk expansion and the positive integral $\int_0^\infty t e^{-st}\,dt$ with the heat semigroup inserted. For unnormalized independent fourth-root phases the exact variance for a Hermitian probe matrix is the sum of the squared off-diagonal entries. Pair the same phases across masses. Variances of the two field means add for independent hot and cold streams, with division by 64 for 64 independent probes per start.

I recomputed the [archived Jacobi data](../physical_period/sea_probes.xz) with dense eigendecomposition, setting the final Radau diagonal by solving the leading-block linear system at the left endpoint. This uses the original raw log quadratic forms before subtracting the two masses. On $N=36,39$ with $a=1/2592$ and $s=1/1024$ I bounded each periodic scalar dispersion below using the alternating Taylor polynomial for $1-\cos x$ through degree eight, $333/106<\pi<355/113$, and the separate quadratic lower bound $8\min(j,N-j)^2/N^2$. Summing with rational outward rounding gives the following results.

| Period | Numerical hot-minus-cold paired log change, outward rounded | Upper bound for ideal variance of the mean difference |
|---:|---:|---:|
| 36 | $[15,19]$ | $172971/10^6$ |
| 39 | $[21,27]$ | $192017/10^6$ |

For independent ideal phases and exact arithmetic the probability of sampling deviations reaching 6 at period 36 or 7 at period 39 is at most $172971/(36\cdot10^6)+192017/(49\cdot10^6)<0.008724$. The archives contain fixed pseudorandom seeds and floating-point recurrences. These intervals are empirical and concern eight-sweep fields at two other periods. At period 45 the deterministic error controls still require numerical or exact values of the anchor traces. The unmodified Wilson vacuum also integrates fields outside the tubes. [Quadrature replay](../physical_period/replay_vacuum_odds.py)
