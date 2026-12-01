# E07: Exact nonzero cubic mixed term at the original commuting rectangle

Independent local proof by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. Uses the pinned 3⁴ Stage30 thermal stencil, corner forest, curvature, ordered cubic and source normalization from [the pointwise fixture](./e07-stage30-pointwise.md) and [signed extraction](./e07-signed-curvature-extraction.md). Upgrades the commuting-slice numerical witness of the [neutral Schur calculation](./e07-stage30-neutral-schur.md). This proves exact pointwise nonzero, **not** a magnitude bound, a sign bound, an integrated signal, a physical Haar average, or E07 closure.

## Original geometry and formal rational function

Let z be a single indeterminate. In the fundamental positive diagonal entry take z⁻⁶ on both fixed spatial marks of the fixture, z⁶ on its variable spatial link e at the nonzero corner s=.006, and z⁷ on f at t=.007. A variable link takes 1 when its corner coordinate is zero; all other links remain exactly identity. Every negative diagonal entry is the inverse of its positive one. At z=exp(i/1000) these are **exactly** the phases used in the original commuting rectangle loop. The fixed marks are exp(.012 T₃), and the variable links are exp(−2sT₃) and exp(−2tT₃), with T₃=−iσ₃/2. Gauge adjoints and inverse transports are Laurent polynomials in z over the Gaussian rationals. The clover uses fundamental plaquettes: the coefficient of T₃ in a single oriented U−U⁻¹ is 4 sin(θ/2) when U=exp(θT₃). The exact 1/8 times four-path normalization is retained.

Use m=−1/2592 and g=1. The physical temporal links are identity except for the antiperiodic seam, so D_W is accretive by at least 1/2−1/2592 on the whole commuting rectangle. Its lifted operator L=D_W+Q†Q obeys the same bound. Quaternionic reality and accretive homotopy preserve the positive value of the oriented, normalized physical Pfaffian N=Pf(CD_W)/Pf(C) on these fields. This is not a positivity assertion for arbitrary gauges.

For the isolated one-internal-pair polynomial, exact finite Gaussian reduction gives the normalized fixed-field tensor C_B=ℓ D_W⁻¹ C⁻¹ F_yᵀ. Here ℓ is the sum of the three internal pairings from (19) with lifted K=L⁻¹C⁻¹, including the incoming adjoint generator and Wilson seam sign. This is the same ordered unnormalized minor divided by actual N on these regular fields, with no absolute Pfaffian or synthetic gauge measure. To test whether the cubic shares the neutral comparator's exact commuting invariance, take the (2,0) component of

    ΔC_B(z) = C_B(s,t) + C_B(0,0) − C_B(s,0) − C_B(0,t).

This is rational over Q(i)(z): all original unitary transports can be expressed by powers of z and z⁻¹ before continuing algebraically, and all inversions of finite matrices are rational. In particular inverse transport does not introduce an independent conjugate variable. The unnormalized gauge weight exp(−S_W/g²)N is not discarded or replaced in any gauge expectation; the assertion here is precisely about the normalized **pointwise** tensor, not the nonrational weight or its integral.

## Exact transfer from the modular witness

One exact specialization where the rational function is defined and nonzero proves that its numerator polynomial is not zero. Set v=1/2000 and specialize the single z to

    z₀ = (1−v²+2iv)/(1+v²).

Compute in the finite field of order p=65537, mapping i to 256 (256²=−1 modulo p). The specialization is legal: the phase and fixed normalization denominators are invertible, all used matrices admit exact modular elimination, and the residual equations are checked. Two charged matrices of dimension 324 use eigenvectors (1,−i,0), (1,i,0); the neutral sector uses (0,0,1). The lift is recombined into the real-adjoint ordered coordinates before Wick contraction. Exact antisymmetry of the local covariance and every Wilson derivative tensor is checked. The four (2,0) residues in order (0,0),(s,0),(0,t),(s,t) are

    53740, 16851, 53096, 4665 (mod 65537),
    ΔC_B[2,0] = 53995 (mod 65537).

A zero Gaussian rational cannot have nonzero reduction at a prime where the calculation is defined. Thus ΔC_B(z) has a nonzero numerator over Q(i). At the original z=exp(i/1000), Hermite–Lindemann (the exponential of a nonzero algebraic number is transcendental) excludes any polynomial root over Q(i). The physical accretivity ensures matrix denominators are nonzero there. Hence ΔC_B[2,0] at the original commuting rectangle is exactly nonzero. [Lindemann, 1882, Über die Zahl π](https://doi.org/10.1007/BF01446522).

This is a counterexample to eliminating the full cubic longitudinal cross term by a bound vanishing at zero transverse amplitude. It does not decide the infinitesimal mixed derivative at a particular corner, a sign or lower magnitude of the finite increment, or cancellation against other ordered Wick terms or under signed Haar integration. A finite-field residue is not a real-valued signal. A higher-dimensional quadrature still has to preserve the actual denominator, weights, and remaining source contributions.

## Replay

    OPENBLAS_NUM_THREADS=1 python3 e07_stage30_cubic_modular.py

The [frozen output](./e07_stage30_cubic_modular.log) includes the exact coherent z₀ residue and all 16 mixed entries. The program uses bounded int64 modular products (each matrix multiply accumulates at most 324·65536² before reduction), primal-order exact residual checks, and no floating source arithmetic, credentials, GPU, or network.
