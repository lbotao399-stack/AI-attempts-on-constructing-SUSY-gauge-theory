# From the microscopic odd-force law to the physical clock: what positivity buys

In the original Wilson–Majorana AP trajectory, [the Wilson-force cubic](../majorana_elimination/wilson_force_cubic_spectrum.md) gives a gauge-singlet odd slab mark and a positive opposite-parity spectral sum. Its refinement-first microscopic power is eleven, and its physical-clock decay rate divided by N tends to zero. This note identifies sufficient *growing-clock* data and gives a sharp-in-kind counterexample to obtaining polynomial physical propagation from moment matching at even many shorter clocks. The counterexample is a finite positive AP transfer, not a Wilson gauge measure.

## A two-clock estimate on the actual slab norm

After identical fixed-width padding w of the two slabs, write H_N(d) for one reflected spin-row norm, or any fixed positive sum of those norms, in the normalization of the cubic theorem. For bounded admissible integer d, coefficients are nonnegative and the two identically marked slabs give reversal symmetry. Diagonalizing the physical transfer and folding the two orientations gives a nonnegative finite measure ν_N on h ≥ 0 such that

    H_N(d) = ∫ [e^{-(d-w)h}+e^{-(N-d-w)h}] dν_N(h).

Here the weight of a pair with λ_i ≥ λ_j is λ_i^{N-2w} times the squared slab matrix element divided by the original partition, with its known scalar normalization. Use half weight for ordered equal-eigenvalue pairs. An earlier admissible reference lag can be absorbed into ν_N if one needs that to guarantee finiteness; this just replaces w by another bounded clock shift and retains the formula. Identical marks (including their reflection and spin adjoint) are needed; a cross reading need not have positive spectral weights.

Let R_N be an admissible integer lag with R_N asymptotic to N/log N, and write S_N=floor(R_N/2). Suppose, for actual common normalized marks at the same mass and coupling,

    H_N(R_N) ≥ c R_N^(-11),   H_N(S_N) ≤ C R_N^(-11)

with c>0 and C finite independent of N. On h > K/R_N the forward R_N image is at most exp(-K/2) times the S_N forward image, and the R_N reverse image is at most its forward image because 2R_N ≤ N. Therefore the R_N contribution above K/R_N is at most 2C exp(-K/2) R_N^(-11). Choose K fixed so that this is ≤ (c/2)R_N^(-11). The two kernels on the low band are each at most one, so

    ν_N([0,K/R_N]) ≥ (c/4) R_N^(-11).

Consequently H_N(N/3) ≥ (c/4) R_N^(-11) exp(-K N/(3R_N)). This is an actual polynomial lower, under only one lower and one upper absolute growing-clock reading, without a consecutive-ratio measurement or a bare comparison divisor. It also directly provides a low-gap mass bound in the physical O(log N/N) window. All constants can be made uniform over spin rows if the two growing-clock bounds are uniform.

More generally the same argument with R_N=o(N) gives a lower R_N^(-11) exp(-C' N/R_N). Thus relative microscopic estimates valid for only polylogarithmic clocks cannot by themselves buy a polynomial physical floor. Exponent eleven can be replaced by any fixed microscopic power.

## Exact short-clock matching need not reach the physical window

Let k=11 and consider the model limiting spectral density on x=e^{-h} in [0,1],

    dμ(x) = A (1-x)^(k-1) dx,
    A = 252/(π^6 (k-1)!).

Then ∫x^d dμ = A (k-1)!/[(d+1)…(d+k)] has the cubic's leading microscopic coefficient. For each N choose M=floor(N^(1/4)) and take the M Gauss–Legendre nodes x_j in (0,1) and positive unit-weight quadrature weights q_j. Set w_j=A q_j(1-x_j)^(k-1). The weighted nodal measure has exactly the μ moments for every d≤2M-k, not merely pointwise convergence. This follows because the total polynomial degree is d+k-1≤2M-1.

For precision about the upper node, all ordinary Legendre polynomials satisfy |P_n(y)|≤1 for y∈[-1,1]. For example the integral formula is the real-valued average of (y+i sqrt(1−y²) cos θ)^n, each term of modulus at most one. Expanding P'_M in the lower Legendre polynomials, integrating by parts and using orthogonality gives the coefficients 2j+1 when j<M and M+j odd and zero otherwise. Their sum is M(M+1)/2. Thus |P'_M|≤M(M+1)/2. Between the largest ordinary node and y=1 the polynomial changes by one; the mean-value bound and x=(1+y)/2 yield 1−x_max ≥ 1/[M(M+1)].

Realize this exactly as thermal transfer, not just as formal positive moment tables. Set W=∑w_j=A/k and p_j=w_j/W. Use a direct sum of two-state blocks with one even and one odd state per block. In block j take transfer eigenvalues a_j and a_j x_j, where a_j^N=p_j/(1+x_j^N), and the odd self-adjoint mark sqrt[W(1+x_j^N)] times the off-diagonal Pauli matrix. Then the ordinary AP partition is exactly one, the positive transfer is injective, the odd mark is uniformly bounded, and the reflected two-arc reading is exactly

    H_N(d) = ∑ w_j [x_j^d + x_j^{N-d}].

In particular for every 0≤d≤2M-k its forward part reproduces the microscopic limiting law exactly while the reverse part is bounded by W exp[-(N-d)/(M(M+1))]. At separation N/3 the full reading is at most 2W exp[-N/(3M(M+1))]. Its spectral mass is *zero* throughout h≤K log N/N for any fixed K and all sufficiently large N. Its rate log H_N(N/3)/N still tends to zero: for any fixed δ>0 the exact moment convergence gives positive quadrature mass on x>1−δ in the limit (polynomial approximation on [0,1]), giving lower rate at least log(1−δ)/3; then let δ→0. The fixture therefore has the leading power eleven, essentially exact matching at increasing short clocks, the genuine AP paired images and fermion grading, and the same subexponential clock property, but no polynomial physical-clock lower.

No claim is made that the Wick microscopic law is exactly μ at all fixed offsets or that this model is a local Wilson system. It demonstrates that the positive spectral/clock argument alone cannot upgrade the current diagnostic. The next quantitative input is a genuinely interacting growing-clock estimate of the two displayed values (or a direct low-gap bound of equivalent strength), not stronger numerical agreement at fixed lattice separations.
