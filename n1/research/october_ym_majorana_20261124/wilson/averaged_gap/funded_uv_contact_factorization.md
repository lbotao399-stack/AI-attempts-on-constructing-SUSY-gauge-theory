# Factorization into the booked fermion contacts on intermediate ultraviolet levels

On the [funded odd-ratio histories](funded_october_clamped_sources.md), retain layers $s,\ldots,j-1$ with $1\le s<j$ before the terminal fermion is set to zero. Write $L_t$ for the product of the first $t$ factors, with $L_0=1$, and $\ell_t=L_t/L_{t-1}$ for the factor of step $t$. Let $a$ be the smallest of the factors from $\max(1,s-1)$ through $j-1$. Suppose along a family of cutoffs that $a\to\infty$ and $gL_{s-1}\to\infty$, where $g$ is the [applicable fine gap bound](funded_october_clamped_sources.md). Then every fixed-order joint alternating source coefficient on these layers converges to the Wick coefficient of the separate, site-diagonal one-step contacts $\ell_t^{-1}C_t^{-1}$, after testing relative to those contacts. The convergence is uniform in the number of retained layers and in bounded gauge-history insertions. More precisely, for any $2q$ Hermitian-orthonormal rows on this direct sum, test the original fields against those rows multiplied on layer $t$ by the already prescribed square root $\sqrt{\ell_t}$ of the step precision. If an arbitrary gauge-history insertion of modulus at most one multiplies the coefficient, its signed expectation differs from the signed expectation of *the same insertion times the separate-contact Wick coefficient* by at most
$$
 C_q\big[a^{-1/2}+(gL_{s-1})^{-1}\big]
$$
for all sufficiently large cutoffs. The rows themselves may be measurable functions of the gauge history. The step precision specifies the size of the comparison in the original fermion variables.

**Comparison of contacts.** Hold the fine fermion and gauge history fixed. As in the [conditional source calculation](october_retained_history_sources.md), compose the normalized Gaussian transforms before any fine fermion integration. Temporarily multiply each of the selected layers and also the terminal layer by $\sqrt{\ell_t}$. On this direct sum the recursion transfers from layer $t-1$ to $t$ by $Q_t/\sqrt{\ell_{t-1}}$. Its one-sided shift has norm at most $a^{-1/2}$. The independent new contact at every step is identity after removing the sitewise charge. The initial contact at the first selected layer is $\ell_s c_{L_s}=I+Q_s c_{L_{s-1}} Q_s^\dagger$, whose difference from identity is at most $3/(2a)$, or zero for $s=1$.

The charge-stripped unrestricted contact is the inverse of identity minus this shift, times the diagonal matrix of these input contacts, times the transpose of the inverse. For every unit vector its quadratic form lies between
$$
 (1+a^{-1/2})^{-2}
 \quad\hbox{and}\quad
 (1+3/(2a))(1-a^{-1/2})^{-2}.
$$
It follows that the unrestricted matrix differs from identity in operator norm by at most $C a^{-1/2}$. Denote this last bound by $e$. On setting the terminal field to zero, taking the Schur complement changes the retained contact by at most $e^2/(1-e)$, since the cross block has norm at most $e$. The resulting conditional contact differs from identity by at most $e/(1-e)$. The unitary site charge can now be restored on each row. The [conditional mean](october_retained_history_sources.md) on layer $t$ has norm at most $3/(2\sqrt{L_t})$ before weighing its rows. The entire weighted mean into retained layers consequently has squared norm at most $27/(8L_{s-1})$.

**Fine coefficients and the signed vacuum.** In the expansion over the $2k$ rows supplied by the conditional mean, the terms with $k\ge1$ have total absolute integral divided by the signed clamped vacuum at most
$$
 (1+C\lambda)
 \sum_{\substack{1\le k\le q\\\mathrm{source\ pairs}}}
 \binom{2q}{2k}(1-e)^{-(q-k)}
 \left[\frac{27}{8gL_{s-1}}\right]^k .
$$
Here $\lambda$ is the funded error for the clamped fine sources; it tends to zero. The bound follows also for gauge-dependent frames because one takes the comass inside the integral. For fixed $q$ the displayed sum is at most $C_q/(gL_{s-1})$ eventually. In the term $k=0$ compare the Wick Pfaffian of the conditional contact with that of the prescribed diagonal contacts. Interpolate linearly between their restrictions to the frame. The derivative is the sum over at most $\binom{2q}{2}$ entries of the difference times a complementary Pfaffian of order $2q-2$, with its orientation. The difference entries are bounded by $e/(1-e)$ and the Pfaffians by $(1-e)^{-(q-1)}$. Multiplying this bound by the absolute-to-signed vacuum ratio $1+O(\lambda)$ proves the claim. This comparison describes a range of intermediate ultraviolet scales in the stated bare mass window. The critical tuning required for an interacting fermion signal is open.

[Independent AI scope review](october_retained_history_review.md)

On the funded schedule this includes a growing interval of actual layers. Let $n$ be the finest mesh index, $P$ the fixed side at level zero and $N$ the fine side. Use $s-1=\lceil n/2\rceil$ and $j-1=\lfloor3n/4\rfloor$. The factors are nonincreasing in fine-to-coarse order and their total product is $N/P$. Thus $L_{s-1}\ge\sqrt{N/P}$ by comparing the mean logarithm in the first half with the mean over the entire sequence. At these prefixes the full $g=c_0/(1+\beta)$ window applies for sufficiently large $n$. The minimum factor in the comparison tends to infinity by the fitted logarithmic cost at the still-diverging underlying level. The uniform error across these $\lfloor3n/4\rfloor-\lceil n/2\rceil$ retained layers is bounded by $C_q[a^{-1/2}+(1+\beta)\sqrt{P/N}]$.
