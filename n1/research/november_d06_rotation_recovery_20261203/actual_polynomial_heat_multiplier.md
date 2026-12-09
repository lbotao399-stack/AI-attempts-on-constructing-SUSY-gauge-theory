# R96 addendum candidate: a uniform free Wilson ℓ¹ heat-multiplier bound deepens the actual second-Born score band

D06 Issue #300 / PR #303, Renko6626; native Dot Astra, no Codex. Distinct candidate following the immutable actual-score proof `5efa4cec7b12388f5ddd1251a45549eafba88c24` (SHA256 `8be205a6a291986e78260bd89cd63cb39b663383942f260b695ae7628ddff3d2`), base PR `1f02ecbbed2306fee0cb969367dcc5fd732badad`. Uses its original source pins, S³ Wilson links, AP free kernel and Hodge–Ward strong local bound. The free heat-kernel idea was suggested by native Dot root and proved here. The *filtered insertion* and Haar score are still on the actual interacting law; no commutativity of the interacting H with its free reference or hopping mismatch is used.

## A. Uniform four-dimensional lattice ℓ¹ bound for the literal free filter

Notation and normalization as in the parent proof. The free AP Fourier multiplier H₀(k) on lifted infinite Z⁴ is γ₅ times `m+Σ(1−cos k_i)+iΣ γ_i sin k_i`, with color identity. Its square is the scalar
```
 q_m(k)=(m+Σ_i(1−cos k_i))²+Σ_i sin² k_i .
```
Choose C sufficiently large that 0<δ≤1−q_m/C²≤1 on the continuous full Brillouin torus and all strict m for β large, and equally ||H'||<C on all actual fields. Write L_m(k)=−log(1−q_m(k)/C²). In a fixed small ball about k=0, q_m≥c(m²+|k|²) uniformly for |m| small: sine controls |k|² and if |k|<c|m| then the nonnegative Wilson term O(|k|²) cannot cancel m. Away from that ball q_m is bounded below uniformly since at m=0 the only zero is the physical origin (the Wilson term removes the doublers). Consequently L_m≥c(m²+|k|²) there in the small ball, and L_m≥c'>0 away. All derivatives to any fixed order are uniformly bounded; ∇L_m=O(|k|) in the small ball since q_m is even and second derivatives bounded.

On the Fourier torus define the matrix K_j(k)=H₀(k) e^(−j L_m(k)), j≥0, h=√(j+1). For every fixed multiindex α including 0,
```
 ||∂^α K_j||_(L²(T⁴);HS) ≤ C_α h^(|α|−3).                             (11)
```
For j≥1, differentiating e^(−jL_m) b times produces terms j^l times products of l derivatives of L_m, with l₁ first derivatives. In the small ball they cost C j^l |k|^{l₁}, and b≥2l−l₁. Absorb the powers of h|k| into half the Gaussian to obtain C_b h^b e^(−c h²(m²+|k|²)). If H₀ is undifferentiated, its norm is ≤C(|m|+|k|), contributing h⁻¹ against another small fraction of the same Gaussian. If at least one derivative hits H₀, its derivative norm is bounded and at least one factor of h was absent in the exponential derivative. Thus the full derivative costs C_α h^(|α|−1) times a Gaussian. In four dimensions the latter's L² norm is O(h⁻²). Away from the small ball, exponential decay e^(−c'j) absorbs every fixed power, giving (11) globally. The case j=0 follows from the fixed smooth symbol, h=1.

For its infinite Fourier coefficients k_j(z), weighted Cauchy–Schwarz, Parseval and (11) give
```
 Σ_z ||k_j(z)||_HS
 ≤ [Σ_z (1+|z|²/h²)^(−3)]^(1/2)
     [Σ_z (1+|z|²/h²)^3 ||k_j(z)||²_HS]^(1/2)
 ≤ C h² Σ_{|α|≤3} h^(−|α|) ||∂^α K_j||₂
 ≤ C h^(−1).
```
The power three is strictly greater than 4/2; all cube-moment terms are counted by finitely many multiindices and constants. At finite N on the AP torus the kernel is its exact signed alias: summing the infinite coefficients at z+Nn with the seam phase of modulus one, by finite Fourier inversion (indeed each j's kernel has finite support). Changing the fundamental representative of an endpoint only changes such a phase. Therefore the absolute block row/column sums of the finite f_J(H₀) are ≤C Σ_{j<J}(j+1)^(-1/2) ≤ C√J. This improves the previous crude J^(5/2) for **the combined deterministic sign-sensitive free kernel**. It does not assert a Gaussian propagator or ℓ¹ bound for the interacting H'. Since the coefficients of (6) are computed after substituting f_J(H₀), the same argument as its Schur bound now gives Σ|c_uv|≤C√J log(2+R).

## B. Same-history local perturbation of the interacting middle kernel

Let D'=I−H'²/C² and D₀=I−H₀²/C² only in this addendum (not Wilson's original Dirac D). Fix a vector supported in B(x,R). Both contractions have propagation two, H have propagation one. With Δ=H'−H₀ the exact telescoping identity, in the indicated noncommuting order, is
```
 D'^j H'−D₀^j H₀ = D'^j Δ − C⁻² Σ_{i+k=j−1}
    [ D'^i H' Δ D₀^k H₀  + D'^i Δ D₀^k H₀² ].                          (12)
```
The sole Δ in each term acts on vectors supported in B(x,R+2j+2), so its restricted operator bound is the same C max local rooted fundamental chord as in the parent proof. For |λ|<C, |λ|^b (1−λ²/C²)^n ≤ C_b (n+1)^(-b/2) for b=1,2 (bound by exponential and maximize; n=0 direct). Hence the sum of products of *surrounding operator norms* for the first term family is ≤C Σ_{i+k=j−1}[(i+1)(k+1)]^-1/2 ≤C, splitting at j/2. For the second family it is ≤C Σ_{k<j}(k+1)^-1≤C log(2+j). The first isolated D'^jΔ costs only a constant. Sum (12) over j<J, including C⁻² from the filter. For arbitrary unit input in B(x,R) one gets a bound CJ log(2+J) times max local chord. This uses spectral smoothing of both operators but no spectral regularity hypothesis on the interacting gauge law. With R>4J, the same rooted local maximal moment (5) applies, giving O_t(J log(2+J) R^(1+ε₀)/√β) when contracted against the actual two near mismatch columns.

## C. New range and status, not the full physical remainder

For any fixed 0<κ<1/5 choose J=floor(β^κ), R=floor(β^(1/5)) and L=floor(β^(1/4)). Then 4J<R eventually. Apply A and B in (9). In place of its right side one has
```
 C_t [ √J R^(−1/t) + J log(2+J) R^(1+ε₀)/√β + √J R²/√β
              + √J log(2+R) β^(−1/8) ].
```
Taking ε₀=1/4, the second term has exponent κ−1/4 (up to a log), strictly smaller than κ/2−1/10 throughout this interval. The Hardy–Ward term has exponent κ/2−1/8 times a log, also strictly smaller. The first and third are each O(β^(κ/2−1/10)) for every fixed 1≤t<2. Therefore for the actual score s_x built with this J,
```
 ||β(B_x+Q_{J,x}−E[B_x+Q_{J,x}]−s_x)||_t ≤ C_{κ,t} β^(−1/10+κ/2).
```
As before, in L² allow arbitrary +ε in the exponent by deterministic polynomial-sup interpolation. Choosing κ=1/10 yields β^(−1/20) for the deeper filter; for κ=1/80 it also removes the log of the original t<2 statement (not the L² eps). Choosing κ close to 1/5 advances the relative suppression threshold for the remaining one-body inverse factor down to |λ|≳C sqrt(A logβ) β^(−κ/2), arbitrarily close in power to β^(−1/10); increasing κ reduces the strength of the score approximation, and the endpoint κ=1/5 is not asserted. Exact O(a²polyβ) angular addback of s and physical-price localization of the retained Q_{J,D} are unaffected. No physical estimate for the entire filtered mark's long covariance, the remaining low-middle resolvent, or D06 follows. No new G, score or route change.
