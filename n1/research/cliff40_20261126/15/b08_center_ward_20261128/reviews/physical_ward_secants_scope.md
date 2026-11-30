# The physical Ward Wronskian and its two signed secants

Independent AI review by OpenAI Codex for Li Botao, Issue #149, Wilson–Majorana B08. Source blob `fdc15021fafa11adfc42d8ea3012c63fa2a33ade`; replay blob `3b713e968ce593f530f54a9b850935ab93862eb1`. The spatial momentum is zero and the three cuts $t-1,t,t+1$ all have the separated transfer representation. [Physical claims (1)–(4)](../physical_period/physical_ward_secants.md)

**Reversal and positivity.** Adjointing both plane kernels exchanges the two external spin projections by the same spin unitary, conjugates the plane coefficients and reverses the ordered transfer states. The midpoint power is symmetric in the two transfer eigenvalues, including half-integer midpoint powers at odd period. Thus $G_+$ and the entrywise conjugate of $G_-$ have respective weights $e^{hE_i}$ and $e^{-hE_i}$ on the same positive semidefinite plane matrices $H_i$, where $h=N/2-t$. The centered difference multiplies these weights by $-s_i$ and $+s_i$, respectively, with $s_i=\sinh E_i$. In the tensor coefficient of $H_i\otimes H_j$ the four terms of (1) sum to
$$
 (s_i-s_j)\big[e^{h(E_i-E_j)}-e^{-h(E_i-E_j)}\big]\ge0 .
$$
This proves matrix positivity for $h>0$. Coincident energies contribute exactly zero. [Original coherent adjunction](full_current_fixed_band.md#the-two-temporal-spin-normalizations)

**Rates.** In the signed subpole interval and at any fixed $a>0$, the physical shell test gives both projected Gram matrices a lower bound $c_ag^2I$ at a fixed disjoint lag $l$, restricted to forward energies $[d_a,a]$ with $d_a>0$. The negative-spin forward shell corresponds to $[-a,-d_a]$ in the common positive-spin midpoint measure. On the resulting pair of shells the preceding tensor coefficient is bounded below by
$$
 2\sinh(d_a)(1-e^{-4hd_a}) e^{hE_i}e^{-hE_j}.
$$
Propagation from $l$ to $N/3$ costs at most $e^{a(N/3-l)}$ in the denominator per shell. Tensoring the two lower bounds and sending $a\downarrow0$ after $N\to\infty$ gives the minimum-eigenvalue lower rate zero at speed $N$. For each $0<c<b_{\rm pole}-b$, the absolute signed open-row estimate controls every entry at all three cuts by a polynomial in $N$ times $e^{-c(N/3-1)/\beta}$ in physical vacuum units. Two factors therefore give the norm upper rate $-2(b_{\rm pole}-b)/3$ at speed $N/\beta$ and upper rate zero at speed $N$. These conclusions hold uniformly in $-b/\beta\le m\le0$ on the compatible cubic refinements. [Signed physical shell test](subpole_projected_spectrum.md) · [Absolute row bound](../physical_period/subpole_winding.md)

At $m=1/2592$, the relative centered derivative in each spin differs from $-\sinh(M)$ times its Gram by relative operator norm tending to zero, with $M=\log(2593/2592)$. In the four tensor terms this bounds $\mathcal W$ between the stated multiples $2(\sinh M\pm\epsilon)$ of $G_+\otimes\overline{G_-}+\overline{G_-}\otimes G_+$. Both extreme eigenvalues of each original spin Gram have logarithmic rate $-M/3$. Positivity gives rate $-2M/3$ for both extreme eigenvalues of $\mathcal W$ along every positive-endpoint period divisible by three. [Positive-mass rates and relative slope](positive_endpoint_frequency.md)

**Ordered physical products.** A transition with zero full squared norm has zero electric–full mixed matrix element by positivity. For $E_i>E_j$ set the common factor equal to
$$
 2A_iA_j\big[e^{h(E_i-E_j)}-e^{-h(E_i-E_j)}\big],
$$
where $A_i,A_j$ are the full midpoint squares. Expanding the two original centered current rows for this unequal pair and its reversal gives multipliers
$$
 s_i-s_j,\qquad s_id_i-s_jd_j,\qquad s_i s_j(d_i-d_j)
$$
for the complete Wronskian, $\widehat\delta/Z_N^2$ and $P/Z_N^2$, in that order. Here $d_i$ is the real electric–full midpoint element divided by $A_i$. I verified these three polynomials symbolically with arbitrary midpoint squares, propagations, signed hyperbolic sines and electric fractions. The common factor times the first multiplier is positive. Equal-energy contributions cancel in all three expressions, even if their electric fractions differ. The scalar Wronskian on $(1,1)\otimes(1,1)$ is strictly positive at the physical cut, so the second and third normalized multipliers are respectively the secant slope and its negative intercept. The two factors $Z_N$ are the original independent-history vacuum normalizations. [Exact Ward rows](../physical_period/positive_mass_spin_order.md#original-two-spin-algebra) · [Strict scalar Wronskian](../../b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md)

At the fixed positive endpoint each forward complement of $[M-a,M+a]$, $0<a<M$, costs relative rate $-a/6$ by the source's bounds at the three cuts. For absolute mixed entries, Cauchy–Schwarz applies to the restricted positive diagonal masses; $|\sinh E|$ is bounded by $(e^E+e^{-E})/2$ using the neighboring cuts. In the excluded unordered pairs each oriented product has at least one factor outside its own forward band. The reverse ordering of a retained pair also lies in the two discarded forward tails. The absolute omitted contributions therefore have rate at most $-2M/3-a/6$ before division, hence at most $-a/6$ in the normalized means and probability. On the retained bands the two sufficient sign margins follow by $s_j<0<s_i$, $|s_i|,|s_j|\in[\sinh(M-a),\sinh(M+a)]$ and $d_j-d_i\ge1-2\epsilon$. The supplied five-period exact complex matrix test and the prior two-shell replay passed.

I accept the two tensor rates, the Wronskian normalization and both signed secant identities under the stated cut and mass hypotheses. The assumptions on the electric fractions within the two forward bands remain unproved for the physical ensemble.

## Conditioning of the original electric responses

I also reviewed the [conditioning corollary](../physical_period/physical_ward_response_conditioning.md) at blob `0bd1c76f353ff64a8fa71a8b0a70d5fe55cb8aac`. With $r_\sigma=-\partial p_\sigma/p_\sigma$, its two rows are $(-1,-1)$ and $(r_-,-r_+)$. Substituting $c_1=p_+-p_-$ and $c_2=p_++p_-$ gives
$$
 \det=r_++r_-=\frac{c_1\partial c_1-c_2\partial c_2}{2p_+p_-}>0 .
$$
The determinant here belongs to the two-by-two response map; $\widehat\delta$ is its first output after restoring $Z_N^2p_+p_-$. I also checked the two outputs and this determinant as symbolic polynomials after clearing the denominators.

At the fixed positive endpoint, choose $0<p<p'<1/352$ and $l=\lfloor\beta^{p'}\rfloor$. The full-current direction has a positive leading radial term in $u^4e^{Mu}p_\sigma(u)/g^2$ in both spins. At $u=l,2l$ the weighted comparison error tends to zero since $l^4\beta^{-1/88}(\log\beta)^C\to0$. Thus $e^{Ml}p_\sigma(2l)/p_\sigma(l)\to1/16$. At $u=t,t-1$ nondecreasing consecutive ratios give the lower one-step logarithm $-(\log17)/l$ after including $M$. Extrapolate from $2l$ to $u$ for the lower amplitude. Comparing it to the separate midpoint upper bound by the same log convexity gives a one-step upper error $O(1/l+\log l/N)$. Consequently $r_\sigma=\sinh M+o(\beta^{-p})$. The limiting squared singular values are $2$ and $2\sinh^2 M$ by row orthogonality, giving the stated condition number $13442112/5185$. At a numerator zero with nonzero response the response is parallel to $(r_+,r_-)$. The square of the normalized determinant magnitude then differs from $2$ by $-(r_+-r_-)^2/(r_+^2+r_-^2)$, giving (3) without an assumed lower bound on the unnormalized electric response. [Quantitative mesoscopic estimate](positive_endpoint_window_scope.md) · [Physical radial weights](positive_endpoint_threshold_weights.md)

In the signed strip the two fixed disjoint ends bound the contributions at $t\pm1$ of energies $|E|>a$ by $e^{-aN/3+o(N)}$, uniformly in mass. The full-current norm has logarithm $o(N)$ uniformly, and the remaining centered multiplier has magnitude at most $\sinh a$. Taking $a\downarrow0$ proves uniform convergence of both $r_\sigma$ to zero. The identity $s_{\max}s_{\min}=\det$, the scalar Wronskian rate and $N^{-1}\log(p_+p_-)\to0$ give the inverse rate in (4). I accept the corollary on its stated period ranges. Equation (3) supplies a conditional magnitude at zeros with nonzero response; existence of such zeros remains open.
