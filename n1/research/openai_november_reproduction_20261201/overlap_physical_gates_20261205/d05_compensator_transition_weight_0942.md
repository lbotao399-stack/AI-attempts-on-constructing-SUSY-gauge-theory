# D05 finite compensator: only the spectral transition window costs precision

Keep the unmodified AP overlap operator, actual gauge law at β = 3 log(N)/π², and compensation hierarchy with fixed floor x = 3/(8N²). This is a pointwise comparison of actual determinant integrands, not a comparison of altered ensembles. Write u = s² for an original squared singular value, z = x(1−u)/u, and A = exp(−γ_E)/z. Let M_k be the maximum of k independent unit exponential variables and Y = log M_k − E log M_k. The exact scalar identities of the fixed-floor hierarchy give
\[
\log(g_k(u)/g_\infty(u)) = \mathbb E E_1(Ae^Y)-E_1(A),
\qquad E_1(a)=\int_a^\infty e^{-t}\,dt/t .
\]
One can recover the scalar identity directly: for a>0,
\[
\mathbb E E_1(aM_k)=\int_0^\infty e^{-at}(1-e^{-t})^k\,dt/t
=-\sum_{j=0}^k(-1)^j {k\choose j}\log(a+j).
\]
The last equality follows by the binomial sum and the difference-of-exponentials logarithm integral. With c_k=exp(−γ_E−E log M_k), setting a=c_k/z gives g_k(u)=u exp(E E_1(aM_k)); equivalently it is the finite product of [u+(jx/c_k)(1−u)] with powers −(−1)^j binom(k,j) for 1≤j≤k. The limiting scalar is u exp(E_1(A)). Both limits at u=0 equal x, by E_1(b)=−γ_E−log b+o(1) and E log M_k finite; at u=1 both equal 1. The original determinant factor is G_k = det(g_k(D†D))^(1/4), retaining the full multiplicity.

## Transition-weight bound

For every fixed 0 < κ < 2, choose k = floor(N^κ). For any fixed Q > 0 there are constants C,c > 0 depending only on κ,Q for which, uniformly in the admitted gauge field,
\[
0\le \log(G_k/G_\infty)
\le \frac{C}{(\log N)^2}\sum_{0<u<1} A e^{-cA}+O(N^{-Q}).
\]
Exact zeros and unit singular values contribute zero. The masses implementing G_k are the original finite affine masses in the hierarchy; their maximum is O(N^(−1+κ/2)√log N), so it tends to zero. No new mass floor is used.

**Proof.** For h(y)=E_1(Ae^y), h′(y)=−exp(−Ae^y) and h″(y)=Ae^y exp(−Ae^y)≥0. Taylor's formula with the centered Y makes the difference exactly E[Y²∫₀¹(1−t)h″(tY)dt]. Put L=log k. Fix R>2 and split at M_k∈[L/2,RL]. On this event every Ae^(tY) lies between cA and C_R A for 0≤t≤1: use exp(E log M_k)/L→1. Hence h″≤C_R A exp(−cA), and E Y²=O(L⁻²). Outside the event use h″≤1/e. For completeness, P(M_k>L+r)≤e^(−r) and P(M_k<L−r)≤exp(−e^r) for 0≤r<L. They give E(M_k−L)²=O(1). For M_k≥L/2, log is 2/L-Lipschitz relative to L, so E[(log(M_k/L))²; M_k≥L/2]=O(L⁻²). Between 1 and L/2 the log square is at most (log L)² and the event probability is at most exp(−√k). For 1/2≤M_k≤1 use the bounded log relative to 1 and P(M_k≤1)≤(1−e^−1)^k; below 1/2 use its density bounded by k t^(k−1) and integrate the log square. These prove the stated centering and variance. On M_k>RL, Y² is bounded by a constant times (M_k/L)², giving tail moment O_R(k^(1−R)); the lower tail M_k<L/2 is exponentially small by the same estimates. Taking R sufficiently large for given κ,Q absorbs the error even after summing over all 12N⁴ slots. The endpoint differences are zero by the hierarchy. This proves the bound.

## What it improves, and what still needs proof

The previous sufficient condition counted all modes below C√log(N)/N. The new sufficient condition is that the sum of the transition weights A exp(−cA) be o(log²N); arbitrarily many deeply ultrasoft modes can qualify as long as their summed squared mass at physical scale is small. For instance, even O(N⁴) singulars ≤N⁻³ contribute at most O(1) to this sum; modes ≥C_Q√log(N)/N have negligible summed weight. This example concerns the criterion, not occurrence of such spectra.

The estimate reduces the implementation error of G_infty, not G_infty's physical pressure relative to the massless partition. The latter still includes the large ratio of the fixed floor to the original tiny positive modes, and exact-zero sectors may carry the finite compensated weight while having zero massless weight. No full D05 gate or score change.
