# A one-bond measurement for separated supercurrents

Keep the physical transfer, spin labels and current of [§§1–4](README.md). In the state $\rho=T^N/Z(N)$, write $w$ for the positive one-bond operator with eigenvalue $l\mathbf 1_{l>L}$ in spin $l/2$, where $L=\lceil A\beta\rceil$ and $A$ is fixed. Its expectation is bounded by $C/\log(1+A)$ by (3). An individual discarded color-contracted kinetic row $Y$ has the form $w^{1/2}Cw^{1/2}/\sqrt\beta$. The operator $C$ divides the generator by $l$ on its positive support and includes the bounded gluino row and the fixed spin coefficient. Color contraction preserves Gauss invariance, $\|C\|$ is bounded by a regulator-independent constant, and $C$ commutes with $w$. Treat the two incident bonds one at a time. Apply the adjoint expression to the creation row.

## The midpoint distribution

With $P_l$ the gauge-invariant projector on the one-bond label, put
$$
 p(l,k)=\|P_l\rho^{1/2}P_k\|_2^2 .
$$
Here $\|\cdot\|_2$ is the Hilbert–Schmidt norm. The two marginals of this positive, symmetric joint law equal the measured physical law $Q$. Completeness of the projectors gives normalization. Schatten Hölder with exponents $4,\infty,4$ gives
$$
 \|\rho^{1/4}Y\rho^{1/4}\|_2^2
 \le\frac{\|C\|^2}{\beta}\operatorname{Tr}(\rho^{1/2}w\rho^{1/2}w)
 =\frac{\|C\|^2}{\beta}
 \sum_{\substack{l,k>L\\\mathrm{bond\ labels}}} l k\,p(l,k).
 \tag{15}
$$
For the first equality of the scalar expressions insert the two spectral resolutions of $w$. In particular only the joint high-spin tail is needed. The contribution of independent marginals to its numerator is $(\operatorname{Tr}\rho w)^2\le C/\log^2(1+A)$. The difference from this term is nonnegative by Hilbert–Schmidt Cauchy–Schwarz with the unit vector $\rho^{1/2}$. If the transfer is tensored with any statistically independent system, its normalized state factors and (15)'s scalar trace is unchanged.

## Physical time fractions

For $0<u\le1$, define the scalar measurement
$$
 M(u)=\|\rho^{u/2}w^u\|_{2/u}^{2/u}.
$$
The subscript denotes the Schatten exponent. In particular $M(1/2)$ is the scalar trace in (15) and $M(1)=\operatorname{Tr}(\rho w^2)$. The same tensor product invariance holds for each $u$, since the extra factor has Schatten norm $\|\rho_{\rm extra}^{u/2}\|_{2/u}=1$. For any actual time fraction $0<s<1$, commuting $C$ with $w$ and applying Hölder with exponents $2/s,\infty,2/(1-s)$ proves
$$
 \|\rho^{s/2}Y\rho^{(1-s)/2}\|_2^2
 \le\frac{\|C\|^2}{\beta}\,M(s)^s M(1-s)^{1-s}.
 \tag{16}
$$

The function $u\log M(u)$ is convex and $M$ is nondecreasing. For $u$ between $u_0,u_1$, interpolate the analytic family $\rho^{v/2}w^v$ on the strip with $v=(1-z)u_0+z u_1$. Imaginary powers on each boundary occur on the outside of the product and are contractions. Interpolation of Schatten exponents gives convexity since $\log\|\rho^{u/2}w^u\|_{2/u}=(u/2)\log M(u)$. Taking $u_0=0$ gives monotonicity since the operator norm on that boundary is at most one. One may prove the strip estimate first with bounded $w$, replacing powers on its kernel by zero, and finite spectral truncations of $\rho$ on the left. The trace powers increase on removal of the $\rho$ truncation since $w^u\rho^u w^u$ increases in positive order. For the truncation $w_R=\min(w,R)$, use instead $\rho^{u/2} w_R^{2u}\rho^{u/2}$ and the same eigenvalue comparison. At finite $N$ the second moment is finite by (4); this controls convergence of the clipped kinetic row in the endpoint quadratic norms and then in (16). Zero scalar traces make the inequality immediate.

For $0<\eta\le1/2$, a bound $M(1-\eta)\le C\beta$ on each source bond gives a uniform canonical two-point bound for the original currents at all actual fractions in $[\eta,1-\eta]$. Indeed §3 bounds the retained kinetic row and the unchanged commutator and magnetic terms in both endpoint quadratic norms. For the discarded row use (16), monotonicity and thermal Cauchy–Schwarz on each pair of terms. An arbitrarily small upper bound for $M(1-\eta)/\beta$ as $A$ increases gives a vanishing truncation error. At a single midpoint, adjacent half-step offsets can be handled from $M(1/2)$ alone. Convexity gives, for $v=2|s-1/2|$,
$$
 M(s)^s M(1-s)^{1-s}\le M(1/2)^{1-v}M(1)^v .
$$
Use convexity on the intervals $[0,1/2]$ and $[1/2,1]$, taking the norm bound one at zero. By (5) and $h\le CN^2$, $M(1)/\beta$ is bounded by a fixed polynomial in $N$. Thus $M(1/2)\le C\beta$ suffices also for $|s-1/2|\le c/\log N$ at fixed $c$. This includes the actual row offsets about a central-time midpoint once $N$ is large.

For each prescribed $b>0$, the unconditional estimate (4) and $h\le CN^2$ give a fixed $A_b$ such that
$$
 \sup_{0<u\le1} M(u)\le M(1)
 =\sum_{\substack{l>L\\\mathrm{bond\ labels}}}l^2 Q(l)
 \le C_b e^{-b\beta}\qquad (\beta\ge N^2).
$$
Here $L=\lceil A_b\beta\rceil$. Absorb $CN^2+C\beta$ and the polynomial in $l$ from (4) into the factorial tail for $l>A_b\beta$. The one-bond test therefore succeeds uniformly on a joint sequence where (13)'s inverse-purity test fails. For each increasing even $N$ take $m=0$ and $g_N\le1/N$ sufficiently small that $Z(N/2)^2/[\beta Z(N)]\ge N$. Existence of these $g_N$ follows at each period from (13). This joint example uses increasingly weak couplings outside the prescribed logarithmic running.

The [independent calculation](midpoint_review.md) gives finite positive-transfer examples with a bounded midpoint and unbounded correlations at larger offsets. They test the inference from one-time information and a midpoint estimate alone.

## Midpoint measurements at two periods

At $t=Ns$ with both $2t,2(N-t)$ integer periods at least three, the same Hölder estimate can be applied with the equal exponents $4,\infty,4$ for the unnormalized transfer. Write $M_{2t}(1/2)$ for the preceding midpoint measurement with the normalized state at period $2t$ on the same spatial lattice. Then
$$
 \|\rho^{s/2}Y\rho^{(1-s)/2}\|_2^2
 \le\frac{\|C\|^2}{\beta}
 \frac{\sqrt{Z(2t)Z(2N-2t)}}{Z(N)}
 \sqrt{M_{2t}(1/2)M_{2N-2t}(1/2)} .
 \tag{17}
$$
Indeed $\|T^{t/2}w^{1/2}\|_4^4=\operatorname{Tr}(T^t w T^t w)=Z(2t)M_{2t}(1/2)$. The remaining power gives the other factor. The scalar partition comparison in (17) has the [finite ordered limit (14)](thermal_purity.md). The later [bound (27)](screening.md) proves exponential decay of the high-spin term in (16) uniformly on every mass trajectory in the stated interval, using the positive endpoint moments. These sufficient tests concern the separated physical current. A coincident scalar contact contains additional operators.
