# Actual flat occupied spin history has a quantitative cutoff-depth limit
OpenAI Codex mathematical research, 28 December 2026 UTC. Concrete source-free kernel supplier toward fixed-retained-state cutoff comparison, not a normalized measure or moment convergence theorem. Exact original schedule and its literal Spin history filters; no reblock.

## 1. Exact original symbol and its infinite-depth candidate
Use Spin history blob 74bd292239c35addb62e0774ca61a0914f78a452, declared input main f921a940c3442c5042eb2b6dbcf6a66bef1e00b7, §§2–3 equations (1),(3)–(6). Fix an actual retained scale s and its increasing schedule, and \(M=M_{s,N}\). For each centered alias r and momentum p on the fixed small complex strip put \(\xi=p+2\pi r\), \(q_r=\xi/M\). Define \(S(z)=\sin z/z\), \(S(0)=1\), and the product over coordinates \(S_4(\xi)=\prod_\mu S(\xi_\mu/2)\). Since the original probability box is \(h_M(\xi/M)=S_4(\xi)/S_4(\xi/M)\), the exact history identity (3) gives for s<N
\[
 H_{s,N}(q_r)=
 \frac{F_{s,N}(\xi)}{S_4(\xi/M)^{m_N}},\quad
 F_{s,N}(\xi)=S_4(\xi)^{m_{s+1}}
 \prod_{t=s+2}^N S_4(\xi/M_{s,t-1})^{m_t-m_{t-1}},
\]
with \(m_t=J_t-1,\ m_t-m_{t-1}\in\{0,1\}\). This algebra uses exactly the literal centered box multiplicity profile of the original schedule.

The infinite product obtained by continuing t to infinity, \(F_{s,\infty}(\xi)\), converges locally uniformly to an even entire function: for each compact ξ, the later factors are \(1+O(|\xi|² M_{s,t-1}^{-2})\), summed by the original ratios≥3. No lower bound on this product at alias zeros is needed. On the actual small p strip it has the same absolute alias majorant as (5), including a copy of \(S_4(\xi)\): the remaining sinc factors have modulus bounded by \(\exp(C|\operatorname{Im}p|_1/M_{s,t-1})\) via the uniform probability interval function, since \(S(z)=\frac12\int_{-1}^1 e^{izu}du\); the geometric sum of exponents is finite. In particular
\[
 |F_{s,\infty}(\xi)|\le C_{J_s}\prod_\mu(1+|r_\mu|)^{-1}.
\]
For the finite H the corresponding bound is primary (5). Constants are in the original fixed retained strip and may depend on its retained index.

## 2. Uniform comparison of nonprincipal aliases
For \(\max_\mu |r_\mu|\le \sqrt M\) and fixed strip, \(|\xi/M|\le C M^{-1/2}\). The exact denominator above has
\[
 |S_4(\xi/M)^{-m_N}-1|
    \le C_{J_s}(\log M)/M ,
\]
because \(S_4=1+O(|\xi|²/M²)\) and
\(m_N\le m_{s+1}+(N-s)\le m_{s+1}+\log_3 M\).
This is an ordinary product estimate on the small branch near1, not division at its zeros. The extra product tail after N obeys
\[
 \left|\prod_{t>N}S_4(\xi/M_{s,t-1})^{m_t-m_{t-1}}-1\right|
 \le C|\xi|²/M²\le C/M
\]
by the same geometric sum. Keeping the first sinc copy in each product and bounding all others on the strip therefore gives
\[
 |H_{s,N}(q_r)-F_{s,\infty}(\xi)|
 \le C_{J_s}(\log M)/M\,\prod_\mu(1+|r_\mu|)^{-1}.
\]
For the normalized vector symbol in (1) and \(\xi\ne0\), the literal unit-scale no-doubler overlap expansion at q=0 is
\[
 M^{-1}\frac{\sin(\xi/M)}{\omega(\xi/M)+k(\xi/M)}
     =\frac{2\xi}{\xi\cdot\xi}+O(|\xi|/M²).
\]
On nonprincipal r with \(\max|r_\mu|\le\sqrt M\), the real part of ξ is bounded below by a positive constant; the chosen fixed small complex p strip gives \(|\xi\cdot\xi|\ge c|\operatorname{Re}\xi|²\) (reduce strip once). The expansion/error is uniform there, using the exact analytic Wilson functions. Thus each difference of the nonprincipal terms in the weighted sum is bounded by
\(C_{J_s}(\log M)/M\prod_\mu(1+|r_\mu|)^{-2}\), up to the smaller symbol error, which is summable.

For the remaining aliases use primary (5) and the same no-doubler cone bound of §3 on \(M^{-1}\sin q/(\omega+k)\). The infinite candidate vector \(2\xi/(\xi\cdot\xi)\) also uniformly bounded on nonprincipal aliases in the chosen strip. The tail sum over any |r_mu|>√M is bounded by \(C M^{-1/2}\) because \(\sum_{n>R}(1+n)^{-2}=O(1/R)\), the other three factors summable. This includes omitted aliases not in the finite centered cube. We obtain, for the nonprincipal analytic vector u of primary §3,
\[
 \sup_{\text{strip}} |u_{s,N}(p)-u_{s,\infty}(p)|\le C_{J_s} M^{-1/2},
\quad
 u_{s,\infty}(p)=\sum_{r\in\mathbb Z^4\setminus\{0\}}
 F_{s,\infty}(p+2\pi r)^2\,\frac{2(p+2\pi r)}{(p+2\pi r)\cdot(p+2\pi r)}.
\]
Here the square is the same analytic square in (1) (the real filter is real on the real torus). All fixed derivatives follow with the same power by Cauchy on a smaller strip. No pointwise estimate of the unremoved principal inverse at p=0 is made.

## 3. Pole removal and actual flat projection convergence
For principal r=0 the same product formula gives \(A_N=H_{s,N}(p/M)^2\to A_\infty=F_{s,\infty}(p)^2\) at \(O(\log M/M²)\) in the strip. Also
\[
 d_N=M\sin(p/M)\to p,\quad
 D_N=M²(\omega(p/M)+k(p/M))\to p\cdot p/2,\quad
 (\omega-k)(p/M)\to2
\]
at O(M^-2), exactly the variables of Spin history §3. The removed denominator
\[
 D_N(1+u_N\cdot u_N)+2 A_N d_N\cdot u_N+
                       A_N^2(\omega-k)(p/M)
\]
and each pole-removed numerator are finite analytic functions of these variables, with the primary uniform gap/bound on a smaller strip. Consequently their analytic projection quotient converges with the worst nonprincipal rate:
\[
 \boxed{\|P_{s,N}-P_{s,\infty}\|_{\rm strip}\le C_{J_s}M_{s,N}^{-1/2}.}
\]
The limit has the same primary constant and first derivative \(P_-,\, i\Gamma\gamma_\mu/2\) at zero. Periodic face transitions follow from the exact finite periodic continuation and uniform convergence on the common centered strip. By Cauchy and contour displacement, each fixed finite derivative order and corresponding slightly weaker exponential kernel moment norm has the same cutoff-depth power, with retained-scale constants. No current numerical result or change of curved reference is inferred. At a fixed adjacent step the corresponding finite analytic rational flat end/Gram maps with their primary gaps also inherit this convergence by resolvent telescoping, with the actual fixed-ratio constants at that step.

## 4. What this does NOT yet supply
This is a quantitative actual flat local reference difference, independent of the unresolved normalized terminal ensemble. To derive a cutoff modulus for the full original source-free curved rows and unmarked arrays, one still needs the **actual depth difference** of the original gauge quadratic/classical predictor and stationary gauge rows (not simply a proof-only averaged Gaussian predictor). Stationary history 2aed01970a66f66d323d33ed362d1e66aabe5280 §2 gives inherited triangular row factors \(C_j L^{-1},C_j L^{-3},C_j L^{-1/2}\) below1/4, and generated terms depending only on earlier rows and the prescribed actual classical data. Its §3 telescopes actual products/inverses for side differences, not a depth-modulus itself. Once one has the actual gauge/classical depth comparison in the common retained norms, the same triangular resolvent differences and the flat estimate above are candidates to close a depth recurrence for the matter rows. The terminal normalized scalar fit β and arrays E,K,z still require their actual common mixed-boundary comparison across two different microscopic cutoffs. No fixed-β0 assertion for the new variable schedule follows: Common §1 keeps the original bare action and only its new β0 band. Original terminal β0 fit on the older history and actual cross-schedule comparison must be used. The present result deliberately does not assume these further steps or claim an effective continuum moment error. No grade.

Independent reviewer 944scope narrow ACCEPT §§1–3: exact sinc multiplicity telescope, denominator small-alias correction O(log M/M), geometric omitted-product tail O(M^-1), actual squared strip alias majorant gives M^-1/2 nonprincipal error, principal O(log M/M²), analytic pole-removed gap and Cauchy/contour kernel convergence. Conditional literal primary (5) and §3 uniform gap. No curved depth difference or normalized source-free state.
