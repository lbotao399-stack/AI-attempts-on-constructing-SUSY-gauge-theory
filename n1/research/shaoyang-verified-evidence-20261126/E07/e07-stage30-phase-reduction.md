# E07: Exact two-link Haar phase reduction, and why the remaining angles are coupled

Independent local finite-geometry calculation by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. Same pinned Stage30 negative-mass 3⁴ thermal fixture as the [neutral commuting check](./e07-stage30-neutral-two-links.md) and [pointwise implementation](./e07-stage30-pointwise.md). This is an exact reduction of a **two-link conditional cap integral with all other links frozen Abelian**; no quadrature of the full signed lattice law is reported.

## A genuine positive-volume two-link Haar cap loses one exact direction

Use normalized SU(2) Haar measure in Hopf coordinates

    U = [[ a, b ], [ −conj(b), conj(a) ]],
    a = sqrt(1−u) exp(iφ), b = sqrt(u) exp(iψ),  0≤u≤1.
    dHaar = du dφ dψ / (2π)².

This follows from uniform measure of the two complex coordinates on S³; the parametrization is singular at its two zero-measure endpoints only. A cap of chord radius d centered at diag(exp(iφ₀),exp(−iφ₀)) is

    sqrt(1−u) cos(φ−φ₀) ≥ 1−d²/2,

which imposes no ψ constraint. In particular for d≤0.01 its radial domain is 0≤u≤d²−d⁴/4, with the exact conditional φ interval from the arccosine. The cap is a full three-dimensional region of the link, not just the u=0 torus slice.

With two freely varying links e,f and all other links in the fixed T₃ circle, simultaneous global conjugation by diag(exp(iχ/2),exp(−iχ/2)) sends (ψ_e,ψ_f)→(ψ_e+χ,ψ_f+χ). It leaves the other link values, the two centered cap tests, the thermal spin seam, the actual Wilson action, the **oriented** physical Pfaffian, and both gauge-invariant rebuilt source coefficients unchanged. For the Pfaffian and all its ordered minors this explicitly uses the determinant-one adjoint field basis transformation, not a positive square root substitute. The same transformation preserves the corner-forest kernel and the identified Wick contractions, so it also preserves the one-internal-pair subgroup of the source numerator.

The two-transverse-phase torus mapping (ψ_e,ψ_f)→(δ,χ)=(ψ_e−ψ_f,ψ_f) is measure preserving. After integrating the unused normalized χ variable, one obtains exactly

    ∫ [w C] dHaar_e dHaar_f
      = ∫ [w C](u_e,φ_e,δ; u_f,φ_f,0) du_e du_f dφ_e dφ_f dδ / (2π)³,

with both cap conditions kept. The same identity with C omitted gives the physical denominator, with its original signed weight w. Equivalently, if the implementation supplies the unnormalized Pfaffian minor, multiply only by the actual Wilson density and apply the invariant measure rule to that signed numerator. Nothing makes the denominator an average of absolute Pfaffians. Taking the ratio still requires a nonzero denominator. This removes one exact direction (6→5), not both transverse directions separately, and only applies conditionally to the specified frozen Abelian background. Generic fixed non-Abelian links break that residual global invariance.

On the commuting slice u_e=u_f=0, the curvature comparator is pointwise constant by neutral color decoupling and can multiply the **joint** weighted denominator exactly. Charged internal cubic terms need not be constant even on that slice. Off the slice, the neutral inverse can couple through transverse links, so the comparator generally must remain in the five-dimensional numerator. The slice has zero measure in the two full Haar caps.

## Exact counterexample to independent factorization of the longitudinal weights

Take far parallel links e=((0,0,1,1), direction 2) and f=((0,0,1,2), direction 2). The actual wrapped Stage30 stencil places them on opposite sides of one common elementary plaquette, with both orientations opposite in that positive plaquette, and neither of the fixed nonidentity marks lies there. No other plaquette reads both. On the commuting slice U_e=exp(sT₃), U_f=exp(tT₃), the only mixed action term is 4[1−cos((s−t)/2)]. Thus the exact mixed rectangle increment is

    S_W(s,t)+S_W(0,0)−S_W(s,0)−S_W(0,t)
       = 4[cos(s/2)+cos(t/2)−cos((s−t)/2)−1].

This alone disproves independent **Wilson-density** factors. For a rigorous counterexample including the **actual fermion weight**, keep |s|,|t|≤0.01 inside the audited holonomy ball and choose g=0.2. Both checked observable and physical Pfaffian branch remain well-defined for the same original m=−1/2592. Since D_W depends additively on distinct links, its mixed derivative vanishes. The physical log-Pfaffian mixed derivative equals −Tr(D_W⁻¹ D_t D_W⁻¹ D_s)/2. Use ||D_W⁻¹||≤M=100/47, ||D_s||,||D_t||≤1 and rank≤8 for both single-link derivatives. Its absolute value is at most 4M². Consequently

    ∂_s ∂_t log w ≥ 25 cos((s−t)/2) − 4M²
                   ≥ 25(1−1/20000)−4M² > 6.8.

The true denominator weight therefore cannot equal a product of independent one-variable factors even on the commuting slice. The weight is smooth in the transverse amplitudes; since the nonzero mixed rectangle increment persists by continuity for sufficiently small nonzero transverse amplitudes near this example, this obstruction is not confined to a gauge-measure-zero slice. It does not prevent a coupled joint quadrature.

## Reproduction

    OPENBLAS_NUM_THREADS=1 python3 e07_stage30_phase_reduction.py

The script checks one common-azimuth shift at strictly positive transverse amplitudes using the actual thermal stencil, source rows, Pfaffian factor and Wilson action, verifies the unique shared plaquette and its rectangle identity, and checks the nonfactorization numerical witness at g=1 and the rational g=0.2 dominance bound. Computed source/Pfaffian values are evidence on the specific finite fixture, not outward enclosures or Haar samples.
