# Strict actual bare projector-metric scalar limit on the original Common trajectory

Signed /root/np_coefficient_rg, Dec28. This is an actual one-point statement on the **microscopic gauge law** of the selected Common construction, with \(N\to\infty\) at fixed physical volume first and then the original volume subsequence. It concerns the definite term of the exact overlap Hessian contact, not a renormalized dimension-six condensate. Primary Words72170af7001bbbb355ebe1409d7f09eb4df5b1f1 Eq(2), Square d9abbdc1ba3f43b8fa719d4d302433128f12b480 (1) empty word \(p_0=\operatorname{Pf}(CD)\ge0\), Startup71c4234fcddd2237c65bbe7ace0651e1700e4e4d §1 actual flag set D, Common actual retained absolute estimate blob12bdbf486f0432f8c14c37b4f4e2107536bf0b27 §1(1) (one microscopic flag, no spin slots, fixed retained t,d; complete line evaluation), Measure1fd51842e3580d4434ec28a75565c891257b1d13 §§1–5 (actual positive-exponent, real positive massive Pfaffian and nonnegative massless, literal free Wilson symbol in §5), literal original Wilson H uniform admitted gap. Companion exact Hessian/neutral scalar ledger notes. No changed gauge law, no stationary surrogate.

## 1. Metric source, positivity and locality

Let \(H=\Gamma D_W\) be the original adjoint Wilson kernel, \(\epsilon=\operatorname{sign}H\), and let \(d_{\ell,a}\) be a normalized original left Haar generator \(T^a=-i\sigma^a/2\) on one link. Define the real nonnegative scalar
\[
 m_\ell(U)=\sum_{a=1}^3\operatorname{Tr}(d_{\ell,a}\epsilon)^2 .
\]
Each derivative is hermitian. The color-sum is gauge invariant: a gauge change at the source endpoint rotates the three left generators by the adjoint orthogonal matrix and conjugates the operator kernel unitarily. The source is uniformly bounded independently of period. Indeed \(H_i=d_iH\) has fixed rank/support on the two link endpoints and a uniform Hilbert–Schmidt bound. For the original uniform admitted gap \(\gamma_0>0\) the spectral divided-difference formula gives
\[
 (d_i\epsilon)_{mn}=
 \begin{cases}
 \dfrac{\operatorname{sign}E_m-\operatorname{sign}E_n}{E_m-E_n}(H_i)_{mn}, & E_mE_n<0,\\
 0,& E_mE_n>0 .
 \end{cases}
\]
Hence \(\|d_i\epsilon\|_{\rm HS}\le\gamma_0^{-1}\|H_i\|_{\rm HS}\). No massless D inverse occurs. In particular no zero-mode exception in this gauge scalar. Using a uniform upper bound \(\|H\|\le\Lambda\), the same formula also gives
\[
 \|d_i\epsilon\|_{\rm HS}^2\ge\frac1{4\Lambda^2}\|[\epsilon,H_i]\|_{\rm HS}^2.
\]

## 2. Strict free lower and exact finite free limit

At trivial free links in the original antiperiodic four-axis spin torus the Wilson symbol at the actual overlap Wilson mass is
\[
 H(p)=\Gamma[-1+\sum_\nu(1-\cos p_\nu)+i\sum_\nu\gamma_\nu\sin p_\nu],
 \qquad W(p)^2=1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\ge1 .
\]
The free sign is \(H(p)/W(p)\), and the two sign projections are \(\Pi_\pm(p)\). A single link \(\ell=(x,x+\hat\mu)\) in color a has Fourier derivative, in the counting-space normalization with V sites,
\[
 H_i(p',p)=V^{-1}e^{i(p-p')x}F_i(p',p),\qquad
 F_i(p',p)=\tfrac12\Gamma[-(1-\gamma_\mu)e^{ip_\mu}+(1+\gamma_\mu)e^{-ip'_\mu}]\operatorname{ad}T^a .
\]
This follows by differentiating the two actual Wilson forward/backward nearest-neighbor hoppings; the phase is irrelevant to the trace. At \(p=p'=0\), \(F_i=\Gamma\gamma_\mu\operatorname{ad}T^a\) and \(\epsilon(0)=-\Gamma\). Thus
\[
 \epsilon(0)F_i-F_i\epsilon(0)=-2\gamma_\mu\operatorname{ad}T^a,
 \qquad \|\,\epsilon(0)F_i-F_i\epsilon(0)\,\|_{\rm HS}^2=32 ,
\]
using spin dimension4 and adjoint generator norm squared2. This is a statement about the smooth symbol; no p=0 mode is inserted in the AP lattice.

For explicit uniform positivity let \(\delta=1/64\), and \(p,p'\) in the coordinate cube \(|p_\nu|,|p'_\nu|\le\delta\). The bounds \(W\ge1\) and \(H(0)=-\Gamma\) give \(\|\epsilon(p)-\epsilon(0)\|\le8\delta+4\delta^2\); the vertex difference is at most \(2\delta\) in operator norm. Thus the commutator-symbol difference is at most \(20\delta+8\delta^2\) in operator norm (and at most \(\sqrt{12}\) times this in HS norm). This is less than \(\sqrt{32}/2\), so the squared HS norm is at least 8 on this cube pair. On all sufficiently large AP tori the fraction of momenta in the cube is at least \(c_\delta=(\delta/(2\pi))^4\), by counting one-dimensional half-integer mesh points. Therefore \(\|[\epsilon,H_i]\|_{\rm HS}^2\ge8c_\delta^2\). With the crude Wilson norm \(\Lambda=11\) one gets
\[
 \operatorname{Tr}(d_i\epsilon)^2\ge 2c_\delta^2/121>0 .
\]
Every factor is independent of V; the \(V^{-2}\) squared Fourier matrix element is paid by the double momentum sum.

In fact the exact free per-link color-summed constant is the convergent positive double Brillouin-zone integral
\[
 m_*=\sum_a\int_{[-\pi,\pi]^4}\!\frac{dp}{(2\pi)^4}
         \int_{[-\pi,\pi]^4}\!\frac{dp'}{(2\pi)^4}
 \frac{4}{(W(p)+W(p'))^2}
 \sum_{\sigma=\pm}\|\Pi_\sigma(p')F_{\ell,a}(p',p)\Pi_{-\sigma}(p)\|_{\rm HS}^2 .
\]
The integrand is continuous analytic on the torus, since the Wilson gap is uniform. The actual AP normalized sums converge to this integral. Hypercubic symmetry makes it independent of the link direction. The preceding bound proves \(m_*\ge6 c_\delta^2/121\); no finite-grid sign inference.

## 3. Same original local weak event and scalar convergence

Take a fixed simply connected box of radius R about the link, with no winding at sufficiently fine cutoff. If every plaquette of a slightly enlarged box has chord ≤\(\tau_N=x_N^{-1/2}S_N\), choose a fixed rooted axial tree gauge on the box. Each non-tree link is a product of at most \(C R^2\) transported plaquettes from a coordinate filling of its tree loop. Thus every transformed edge on the needed inner box has distance \(\le C R^2\tau_N\) from identity. Extend the site gauge arbitrarily outside. The gauge-invariant \(m_\ell\) is unchanged. No outside gauge smallness is asserted.

Uniform resolvent locality compares the derivative to its free value with error independent of volume. In fact
\[
 d_i\epsilon=-\pi^{-1}\int_{\mathbb R}(H-i\omega)^{-1}H_i(H-i\omega)^{-1}d\omega .
\]
Let \(P_\ell\) project onto the two link endpoint spin/color spaces. In the above gauge the difference of H and free H has operator coefficient bound \(\eta=C R^2\tau_N\) in the inner box and a uniform bound everywhere. The resolvent identity
\((R_U-R_0)P_\ell=-R_U(H_U-H_0)R_0P_\ell\), together with the fixed admitted gap exponential locality of \(R_0P_\ell\), gives
\[
 \|(R_U-R_0)P_\ell\|_{\rm HS}
 \le C(\eta+e^{-cR})(\gamma^2+\omega^2)^{-1},
\]
with \(\gamma>0\) the smaller gap; the same for the adjoint rows. The finite-rank \(H_i\) differs from its free value by at most \(C\eta\) in HS norm. Splitting the product in the derivative integral and using the uniform resolvent norm yields an integrable bound, hence
\[
 |m_\ell(U)-m_\ell(1)|\le C(\eta+e^{-cR})
\]
on the actual good local event. The constants are microscopic Wilson gap/locality constants, not dependent on the inverse overlap D or the physical volume.

The original Common positive vacuum probability law is \(p_0(U)d\mu(U)/\mathcal Z\), Words(2) and Square(1) with the empty word. For an actual bare flag at one specified site, Common retained absolute estimate (1) with I empty and q=1, followed by its complete original fixed-t line evaluation, gives
\(\mathbb P(D\ni v)\le C_{t,d}e^{-S_N^{3/2}}\).
Here t,d are fixed before the cutoff limit, and the same original normalized gauge law is used. Startup §1 says D is precisely the set of sites incident to a plaquette above \(\tau_N\). A union over sites in the above fixed box bounds its failure probability by \(C_{t,d}R^4e^{-S_N^{3/2}}\); no statement about global all-good configurations or uniform volume constant. One may choose \(R\) fixed then large after cutoff, or \(R=C_1\log(1+1/\tau_N)\) because the one-event estimate is uniform in its site and the union has only polynomially many sites. The box remains much smaller than the microscopic torus. On the failed event use the uniform metric bound from §1.

Consequently the actual normalized expectation under the original selected cutoff-first law satisfies
\[
 \lim_{N\to\infty}\omega_{d,N}(m_\ell)=m_*>0
 \qquad\text{for each fixed selected physical period }d .
\]
Indeed \(R^2\tau_N\to0\), \(e^{-cR}\to0\), and the rare-event term tends to zero (the AP free finite sums converge as well). The limiting number is independent of d, so the subsequent original volume subsequence has the same limit. This proves a strict actual microscopic lower, for example \(m_*/2\) at all sufficiently fine cutoffs for each fixed d. No assertion uniform in d before the cutoff limit.

## 4. What this contributes to the scalar contact

For the exact bare Pfaffian Hessian, the definite sign-metric term was \(-\frac14m_\ell\) after summing the three generators. Its actual normalized vacuum limit is consequently the **strict negative ordinary free scalar** \(-m_*/4\), without estimating any singular local D inverse. This is real progress on the original scalar contact, not a nonperturbative finite-part signal. Its original identity subtraction must be carried in the uncentered source ledger, and the off-diagonal acceleration in that exact Hessian trace remains. Hence no sign conclusion for the complete Hessian or \(j_i^2\) or the physical neutral \(X_6\) vacuum mean follows. The salient unresolved supplier is a bound for the complete original acceleration/force scalar after the same affine subtraction and high source matching. No score change.
