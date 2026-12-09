# D05: sharp directional pressure test for the calibration-matched Poisson compensator

Use exact AP half-overlap, original collar, N=32·3^j, β=3 log N/π² and the whole original gauge/source hierarchy. Let x=3/(8N²) be the physical squared soft floor, p the exact massless Pf and Z₀ its actual gauge integral. This improves the 10:12 auxiliary positive compensator so it is sandwiched by the original fixed-floor G∞ and G₃, while its pressure has a sharp two-positive-scale test. No actual evaluation of the needed mass ratio or derivative is assumed.

**Choose a calibrated dilation law.** Let c=e^(−γ_E), s=σ²∈(0,1), z=s/[x(1−s)]. For R random with Elog R=0 define ℓ(z)=E E₁(c z/R), η(z)=E exp(−c z/R), g_P(s,x)=s exp ℓ(z), with endpoints g_P(0,x)=x, g_P(1,x)=1. Choose R to be a mixture (1−ε)δ_{r₀}+ε Gamma(shape 3, scale L), r₀=exp[−ε E_Γ log R/(1−ε)], first fixing a large L to match the exponential spectral ruler of 10:12, then choosing ε>0 sufficiently small. This use of shape 3 ensures finite first and second inverse moments, uniform as ε↓0, while retaining the fixed exponential upper tail independent of N. No independently integrated gauge weights are averaged. The scalar expectation is within each eigenvalue at the same original history; G_P(U)=det[g_P(D†D,x)]^¼.

**Exact scalar direction, no exponent loss.** We claim η(z)≥1−exp[−ℓ(z)] for all z>0. At small z, Elog R=0 and c=e^−γ give
 ℓ(z)=−log z + c z E R⁻¹ + O(z² E R⁻²),   η(z)=1−c z E R⁻¹+O(z² E R⁻²).
Indeed E₁(A)+γ+log A=∫₀^A (1−e^−t)dt/t, whose difference from A has absolute value ≤A²/4. Thus the sign margin is (1−c E R⁻¹) z+O(z²), uniformly positive on a fixed small interval for all sufficiently small ε because E R⁻¹→1 and c<1. For large z use ℓ(z)=∫_z^∞η(y)dy/y. In the Gamma component the substitution r=√λ u gives, for λ≥1,
 η_Γ(λz)≤λ^(3/2) exp[−2(√λ−1)√(c z/L)] η_Γ(z),
 by u/L+c z/u≥2√(cz/L). The atom obeys the same type of bound for z≥1, uniformly with r₀ in fixed [1/2,2]. Integrating λ≥1 yields ℓ(z)≤C z^−1/2 η(z) on z≥1, hence ℓ≤η beyond a finite threshold uniform in small ε. On the remaining compact z interval, at ε=0 the desired strict inequality follows from
 E₁(t)<−log(1−e^−t),
 since the right side integrates e^−y/(1−e^−y) and the left integrates e^−y/y over [t,∞). The mixture and its atom vary continuously in ε uniformly on that compact interval, giving the claim.

Since x∂_xℓ=η, this means x ∂_x(g_P−s)≥g_P−s, so for every 0<ρ<1,
 0≤g_P(s,ρx)−s≤ρ[g_P(s,x)−s].
The endpoints obey it exactly. This proof uses monotonicity of the scalar excess divided by the floor, not an unproved convexity assumption on geometric means.

**Same-floor sandwich, with a genuinely Poisson ultraviolet kernel.** Jensen applied to y↦E₁(cz e^−y) (strictly convex) gives g∞≤g_P. For the upper bound, the original g₃ at the same fixed floor has log(g₃(s,x)/s)=−log z+(11/16)z+O(z²) at z↓0 (c₃H₃=11/16 from the exact three-mass product), strictly larger than c E R⁻¹ for ε small. At z→∞ the subordination scalar ℓ(z) decays exponentially in √z (split R≤√z, then bound the Gamma tail; r₀ is bounded), and g₃ log correction is of order z^−3 with positive coefficient. These give uniform strict bounds outside a compact interval. On the compact interval use strict g∞<g₃ (original fixed-floor theorem) and continuity in ε. Thus g∞≤g_P≤g₃ pointwise for all s,x at the same floor, equality of floors and unit endpoints included. Original bounded terminal row domination transfers with the same physical floor constant. The Gamma tail still gives η(z)≥c_L exp(−C√(z/L)) by restricting R to [√(Lz),2√(Lz)] for z≥1. Choose L as in 10:12 so η(z) absorbs its linear-exponential spectral ruler; reducing ε only changes the prefactor, not the exponent. Therefore the existing unrestricted separated calibration bound c₁≤C_a N² J_P(a x) is valid for this sharpened choice, where J_P(x)=∫G_P(x,U)dμ_β. No counted soft window or exact-zero exclusion enters.

**Original-law necessary and sufficient pressure margin.** In the actual untwisted adjoint AP spectrum every nonunit singular value, including zero, has multiplicity divisible by four, by quaternionic conjugacy and the original index divisibility. Thus write G_P as an integer product over quartet factors g_P(s_i,x), and p as the product s_i. Expand the nonnegative product in excesses g_P−s. Every nonconstant monomial contracts by at least ρ under x→ρx, so
 0≤G_P(ρx,U)−p(U)≤ρ[G_P(x,U)−p(U)]
 on all histories, including exact vacuum zeros. At each fixed cutoff the coefficient ρ is sharp as x→0 with one exact quartet and other modes nonzero; the quartet contributes x alone and the rest tends to its reduced massless product. Integrate to obtain
 Z₀/J_P(x) ≤ J_P(ρx)/J_P(x) ≤ ρ+(1−ρ) Z₀/J_P(x).
Consequently at the original fixed physical trajectory a bounded J_P(x)/Z₀ is equivalent to the existence of fixed ρ<1, δ>0 such that J_P(ρx)/J_P(x)≥ρ+δ uniformly eventually. The same is true at any desired fixed dilation a x used in the calibration. In particular a ratio merely bounded below positively does not suffice.

There is also a one-direction actual pressure sufficient test at the evaluated floor. Exact differentiation (finite volume and 0≤η≤1) gives
 ∂_{log x}log J_P(x)=(1/4) E_{ν_{P,x}} Σ_i η(s_i/[x(1−s_i)]),
 where ν_{P,x}=G_P(x)dμ_β/J_P(x), η=1 at exact zeros, η=0 at unit s, and the summation is over all original slots. Differentiating the excess contraction at ρ→1 gives x J_P′(x)≥J_P(x)−Z₀. Thus an original-law directional trace-pressure strictly below 1 by a fixed amount suffices: if the displayed slope≤1−δ, then J_P(x)/Z₀≤1/δ. This threshold is the exact single-quartet scale, not a free-mass or bulk limit. The log pressure is also convex in log x since each log g_P is convex in log x and Hölder preserves this under the positive original integral; a bounded ratio at the evaluated floor implies a slope <1 on some fixed smaller floor by the corresponding secant, but no implication from a slope at the smaller floor back to boundedness at the larger physical floor is asserted.

**Limitation.** No positive above-threshold two-floor margin or below-threshold slope has been shown for the actual unrestricted running gauge ensemble. The result is a sharp check on a strictly better tailored compensated partition and isolates its exact missing directional estimate. Neither an O(V) pressure estimate nor merely positivity of these ratios establishes the D05 normalization or a nonzero common Wick excess. No gate or score change.

Orientation check: let h_i(x)=g_P(s_i,x)−s_i. Product expansion gives G_P(x)−p=Σ_{∅≠S}∏_{i∈S}h_i(x)∏_{i∉S}s_i. Each term contracts by ρ^|S|≤ρ, so the integrated inequality is in the stated ≤ direction even with multiple exact quartets (their leading contraction is ρ² or stronger, not equality). More precisely a history with q zero slots obeys G_P(ρx)/G_P(x)≤ρ^(q/4), since its q/4 exact x factors contract and positive-mode factors are monotone. Hence a measured secant above ρ cannot be supplied solely by any number of exact zero quartets; deciding its full margin still needs original massless-neutral visibility.


## Positive curvature of the actual log pressure

One can compute the curvature without a second ensemble. Write \(r=\log x\), \(a_i=c s_i/[xR(1-s_i)]\), \(B=\tfrac14\sum_i \mathbb E_R e^{-a_i}\), and \(F(r)=\log J_P(e^r)\). The derivative proof above and the bounded finite-dimensional spectral derivatives give the exact identity
\[
F''(r)=\tfrac14\,\mathbb E_{\nu_{P,x}}\sum_i \mathbb E_R [a_i e^{-a_i}]+\operatorname{Var}_{\nu_{P,x}}(B).
\]
Zero and unit slots contribute zero to the first term; an exact zero slot still contributes one quarter to \(B\). Thus fluctuations across gauge histories are retained and have a positive sign. For example, if a true native upper bound \(C\) on this full right side holds on \([\log(\rho x),\log x]\), an independently certified \(F'(\log(\rho x))+\log(1/\rho)C<1-\delta\) suffices at the physical endpoint; bounding the first term alone is not enough. No such ambient variance bound is asserted.
