# Native flat AP Schur at arbitrary odd ratio: fixed-coarse-volume gap, and volume no-go

Pins: original general-L bare direct Gaussian lift described at a901387556ac578738baa8c5e0c5360bcc865656, conditional_measure/CONTINUE.md lines 44–70 (coefficient L, mean Qλ/√L, real scalar L^(-6V_c), mass window 2/[L³(L²−1)]); literal AP centered path and spinor source convention in the prior exact native stencil/12→4 packet. No Calendar construction or nonflat transfer inferred.

Let odd L, even coarse side n_c∈4N, n_f=L n_c. Keep n_c fixed first (the necessary 704 illustrative geometric anchor is legitimate as a side, not a working Fits history). At literal physical U=I, use antiperiodic spinors in time, periodic in other axes, on the covering lattice. This is exactly the native time seam representation, not periodic extension. Flat Q is the L^4-cell sum with coefficient L^-2 at centered blocks; signs of within-cell paths crossing time seam are encoded by this quasiperiodicity. Thus QQ*=I and Q does not change spin. At m_L in the true bare mass window, use D_m with dimensionless Wilson symbol
```
D_m(p) = (m + Σ_j(1−cos p_j)) I + i Σ_j γ_j sin p_j .
M_L = D_m + Q*Q.
S_L = L[I−Q M_L^-1 Q*].
C_L = S_L^-1.
```
This is the physical normalized retained covariance C_L; Gaussian color/charge conventions produce equivalent singular norms (Q^T in fixed original real spinor convention).

At flat AP, the smallest singular value of D_0 is at least 2 sin(π/(2Ln_c))≥2/(Ln_c), since each Wilson nonnegative real term and sum of sine-squares dominate the time contribution. For fixed n_c and all sufficiently large L, |m_L|≤1/(Ln_c), so ||D_m^-1||/L≤n_c. Real part of D_m is also positive for sufficiently large L, since 1−cos(π/(Ln_c))≥2/(L² n_c²) while |m_L|=O(L^-5). Hence M_L is invertible (orientation continuation from real m>0). Exact Schur algebra gives
```
C_L = (I + Q D_m^-1 Q*)/L,
||C_L|| ≤ 1/L + n_c .
```
In particular the physical inverse blocked operator already has a lower singular bound uniformly in L at fixed n_c.

## Uniform covariance gap (the opposite singular direction)

On each coarse Fourier momentum P, coarse time is AP: P0=(2k+1)π/n_c mod 2π, thus neither 0 nor π. Spatial coarse momenta are periodic. Fine aliases p=(P+2πr)/L are taken in principal fine cube. The factor in coordinate j of the Q alias *squared* weight is
```
w_{L,j}(P_j,r_j) = sin²(P_j/2) / [L² sin²((P_j+2πr_j)/(2 L))].
```
At P_j=0 it is 1 for r_j=0, zero for all other aliases (exact finite sum). Normalization follows either from QQ*=I or finite discrete Parseval. Hence C_L(P) converges for each P to `−i γ·v(P)` where
```
s=P+2πr,  r∈Z⁴,
w_j = (2 sin(P_j/2)/s_j)² (same zero convention),
v(P) = Σ_r [∏_j w_j] s / |s|² .
```
Proof passes the limit inside the alias sum: in the principal fine cube, sin(|p_j|/2)≥|p_j|/π, so alias weights are dominated by summable product c(P)∏_j(1+|r_j|)^−2 (with delta for P_j=0). Uniform `||D_m^-1||/L≤n_c` supplies the operator domination. For each fixed alias, m_L L→0 and exactly L^-1 D_m^-1→−iγ·s/|s|². Charge components do not affect singular norm.

For 0<P0<π, pair temporal aliases r0=k and r0=−k−1, k≥0, keeping all spatial aliases fixed. Their scalar temporal contribution is a positive common factor times
```
f(P0+2πk) − f(2π(k+1)−P0),
f(x)=1/[x(x²+|s_spatial|²)], x>0 .
```
f is strictly decreasing, and first argument strictly smaller. At least one spatial alias has positive weight. Thus v0(P)>0 (negative P0 follows by odd symmetry), and the temporal cancellation that would occur at P0=π is absent in the even-coarse-side AP spectrum. Clifford algebra gives all singular values of −iγ·v equal to |v|. There are only finitely many P at fixed n_c: min_P |v0(P)|>0, so for all sufficiently large odd L, `σ_min(C_L)≥½ min_P |v0(P)|`. A constructive lower for each P uses only the k=0 temporal pair and r_spatial=0, not an unevaluated alternating tail. This proves a uniform-in-L two-sided physical covariance conditioning bound on a fixed allowed coarse side; constants depend on n_c. No claim uniform across changing n_c.

## Which normalization matters, and what fails at expanding coarse side

Unrescaled inverse block is `(I−Q M_L^-1 Q*)^-1 = L C_L`; its operator norm grows like L at fixed n_c, while unrescaled Schur gap shrinks like 1/L. Conversely `C_L` and `S_L` have uniform bounds as proved above. Woodbury and `||Q||=1` give `||M_L^-1||/L ≤ n_c+n_c²||S_L||` for sufficiently large ratio. There is a matching lower scale: choose a spatial flat alias p1=2π/L (coarse P1=0), p0=π/(Ln_c), others zero. Q annihilates that mode exactly. The singular value of M on it is O(1/L), so true fine *lifted* `||M_L^-1||=Θ(L)` (fixed n_c) and `L M_L` is gapped from zero, although its upper norm need not be bounded. A fine massless Wilson inverse or Wilson real-part bound is not the same operator as the coarse Schur covariance: pure real-part lower at flat is only order L^-2 here.

A scale bound independent of **both** L and n_c is false. At coarse P=(π/n_c,0,0,0), temporal k=0 paired lower alone is
`4 sin²(P0/2)[P0^-3−(2π−P0)^-3]`,
which tends to infinity like 1/P0 as n_c→∞. For each even n_c choose odd L large enough for the proven finite-set convergence; then `||C_L||` is unbounded and the physical S_L gap tends to zero on that legitimate flat AP sequence of side pairs. Neither sequence is asserted a working physical Calendar history. A different volume-dependent normalization would have to be specified and paid explicitly, not inserted into the original W5 coefficient.

This isolates a reusable analytic supplier: an appropriate rescaled **flat** covariance is regular on a fixed nonzero AP coarse torus, while the native unrescaled inverse or joint-IR scaling cannot meet the same uniform bound. Source jets/forced flags, interacting positivity and original `Fits/Rep` still require their own quantitative proof on the same physical law. No large solve/Git.
