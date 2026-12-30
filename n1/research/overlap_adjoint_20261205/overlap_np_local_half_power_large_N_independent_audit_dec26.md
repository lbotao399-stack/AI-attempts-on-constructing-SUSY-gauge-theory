# Independent audit and exact constant for the large-N half-power sign criterion

26 December UTC. Reviewed overlap_np_toron_local_half_power_large_N_sign_dec26.md and the actual N8 residue proof. ACCEPT. This is a uniform sign criterion for the fixed-geometry β-first coefficient, not a uniform β-asymptotic along β∼log N.

## 1. Singular reduction and trapezoid remainder

With L=2Σaμ and aμ=1−cos pμ, direct differentiation yields b''_μ=2cos pμ/L−4 sin²pμ/L². Average over μ and use Σ cos=4−L/2, Σ sin²=L−Σa². Hence

 (1/4)Δ b = 1/L−1/4+Σaμ²/L².

The final two terms are bounded with derivatives of order j ≤C_j |p|^-j. Near p=0 the exact identity R+B=Σ sin²/(R−B), valid on that punctured neighborhood, gives f−b=log(Σ sin²/L)−log(2R(R−B))=const+symbol order2. Consequently second derivatives are bounded order0. Elsewhere f and b are smooth since the only physical overlap zero is p=0; the algebraic identity need not be used at other corners where both its numerator and denominator vanish. The torus integral of ∂1²(f−b) is zero by integrating the first derivative O(|p|) across the puncture (boundary area O(r³)), or distributionally.

For any such bounded order0 remainder use smooth dyadic annuli λ≥c/N and a core radius O(1/N). A shell's derivative L1 norm is C λ^{4−j}, so periodic trapezoid/Poisson summation difference from N^4/(2π)^4 times its integral is O(N^{4−j}λ^{4−j}) for j>4, uniformly in the half-grid phase. The sum over scales is O(1); the core likewise contributes O(1) (bounded number of grid points and volume O(N^-4)). This proves the actual O(1) unnormalized errors, not just o(N²), and omitting the periodic zero of a bounded remainder is harmless. Coordinate-permutation symmetry of each isotropic grid permits replacing the single-axis b'' sum by this averaged Laplacian. Thus Δ_N=D_N+O(1), D_N the AP-minus-periodic nonzero sum of 1/L.

## 2. Exact heat scaling and domination

The finite-dimensional reciprocal heat identity, excluding the periodic zero, gives

 D_N/N²=∫_0∞ [Θ_{N,1/2}(N²u)^4−Θ_{N,0}(N²u)^4+1]du,
 Θ_{N,a}(t)=Σ_{k=0}^{N−1}exp[-4t sin²(π(k+a)/N)].

Finite sums permit this identity without conditionally summing the zero mode. Centered momentum reindexing and sin lower bound give limit θ₂(T), θ₃(T), T=4π²u, at each u>0 by dominated lattice Gaussian bounds. Large u uniform exponential domination for Θ_AP and Θ_P−1 follows from the same lower bound.

At small u, one must bound the difference not the individual fourth powers. Discrete Poisson gives Θ_{N,a}(t)=N Σ_m p_t(mN)e^{2π i m a}, where p_t is 1D continuous-time nearest-neighbor walk with Fourier e^{−2t(1−cos p)}. Its maximum ≤C(1+t)^−1/2 by elementary Fourier integral. Split convolution p_t(n) into terms where either summand has magnitude ≥|n|/2, giving ≤C(1+t)^−1/2 Pr(|X_{t/2}|≥|n|/2). Even moment 2k from exp[2s(cosh z−1)] is polynomial of degree≤k with no constant, so p_t(mN)≤C_k(1+t)^−1/2(t+t^k)/(mN)^{2k}. Sum all nonzero m in Poisson and use maxΘ≤C min(N,1+u^-1/2). For u≤N^-2, t≤1, product maxΘ³ times the difference bound is O(u N^{6−2k})≤C u if k≥3. For N^-2≤u≤1, t≥1, N(1+t)^−1/2≤u^-1/2, (t+t^k)/N^{2k}≤2u^k, thus fourth-power difference O(u^{k−2}). Both integrable uniformly; the +1 harmless. This supplies exact dominated convergence without relying on absolute summability of inverse-Laplacian images in four dimensions.

The elementary parity reindexing gives θ3(T)^2=θ3(2T)^2+θ2(2T)^2, θ4(T)^2=θ3(2T)^2−θ2(2T)^2, θ2(T)^2=2θ3(2T)θ2(2T), hence θ3^4=θ2^4+θ4^4. Poisson gives θ4(T)>0, and pairing alternating m odd/even terms yields θ4(T)<1, strictly at every finite T>0. Thus C_*=∫_0∞[1−θ4(4π²u)^4]du is finite and strictly positive. The sign criterion Δ_N≥−1/9 consequently holds for every sufficiently large even isotropic N.

## 3. Additional exact value: C_*=log 2 / π²

This constant can be evaluated by Jacobi's classical four-square theorem. Let r_4(n)=8 Σ_{d|n,4∤d} d count integer four-square representations. The sign of each theta4^4 term is (−1)^{m_1+…+m_4}=(−1)^{m_1²+…+m_4²}. Therefore for Re s>2,

 ∫_0∞ T^{s−1}(1−θ4(T)^4)dT
   = Γ(s) Σ_{n≥1}(−1)^{n+1}r_4(n)n^-s.

The unweighted Dirichlet series from four-square formula is 8(1−4^{1−s}) ζ(s)ζ(s−1). Its odd-n subseries is 8(1−2^{-s})(1−2^{1−s}) ζ(s)ζ(s−1). Twice the latter minus the former simplifies to

 8(1−2^{1−s})(1−2^{2−s}) ζ(s)ζ(s−1).

The heat integral is holomorphic on Re s>0 (bounded integrand at small T, exponential tail at large T); analytic continuation to s=1 is therefore justified, not naive summing a conditionally convergent alternating lattice series. Use (1−2^{1−s})ζ(s)→log2, 1−2^{2−s}→−1, ζ(0)=−1/2, Γ(1)=1. The integral at s=1 equals 4log2. Since T=4π²u,

 C_* = log 2 / π².

Independent mpmath evaluation of the heat integral agrees .0702304927726828764; the exact identity is not inferred from numerics. Thus along large even isotropic N,

 Δ_N/N²→log2/π²,   α/c00→4 log2/π².

These are asymptotics of the finite central Gaussian prefactors; they establish the sign of each sufficiently large fixed-volume half-power coefficient but not a uniform bound on its magnitude, β validity threshold, or physical continuum anomaly normalization.
