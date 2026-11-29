# Flat W4 positivity and exact GW via one-dimensional polar factor

Pins: original massless z=1 W4 Eq.(4) contact at commit 7149adc7a1d6f8c3618a2a1350f8f26f76af1090, blob c045b3de441d0ef35dae4a8c07339cdd7f517cb5. Exact local jets and finite stencils are the vector proof SHA256 2d9356947957c8055ff54e5bea5a7a1116c689e60e51da5f11654ab553829005 and scalar proof SHA256 fb9c15e0502d117f2dbe1a33f941709ca11a4e9e0f01463f0b392e7f507e8081. This is a flat analytic approximant with exact low jets, not approximation to the exact W4 symbol uniformly to arbitrary tolerance, a curved/Gauss identity, W5 or C14 closure.

Use C_j=1−cos p_j, S=Σ C_j, and E2,M21,E3 as in the scalar proof. Let A_W=S and B_W,j=sin(p_j). Take finite jet corrections
```
δA = −E2/3 − (11/90)M21 − (7/30)E3,
δB_j = sin p_j [−(S−C_j)/3 − (7/60) C_j(S−C_j) + (1/60) Σ_(k<l;k,l≠j) C_k C_l].
```
The second coefficient uses sin(2p_j)−2sin p_j=−2 sin p_j C_j. Choose λ≥16, fλ(S)=1/(1+λ S²), u=1−(A_W+fλδA), b=B_W+fλδB. Since fλ=1+O(|p|⁴), this matches the actual scalar through degree6 and vector through degree5; corrections vanish exactly on axes.

Uniform gap: r_W²=(1−S)^2+Σ sin²p=1+2E2≥1 and r_W≤7, the latter since C_j≤2 and E2≤24. As E2≤3S²/8 and S E2=M21+3E3, |δA|≤(3/8)S²(1/3+11S/90)≤S²/2 on 0≤S≤8. The relative bracket in δB is bounded by S/3+(3/80)S² using C_j(S−C_j)≤S²/4 and the transverse sum ≤S²/2. Multiplying by ||sin||₂≤√(2S) gives ||δB||≤S^(3/2) there. Since t^(3/2)/(1+t²)≤1 on t≥0, the Euclidean perturbation is bounded by 1/(2λ)+λ^(−3/4)≤5/32. Therefore r=√(u²+|b|²) lies in [27/32, 8]. The exact flat correction is
```
Dλ = I − (u I − iγ·b)/r.
```
The real scalar lies in [0,2]; U=1−Dλ is unitary and gamma5-Hermitian in the original Euclidean convention, so {γ5,Dλ}=Dλ γ5 Dλ. Also b_j/sin p_j is strictly positive by at most 1/(6√λ)+3/(80λ) modification. Thus b=0 only at corners, and at every nonzero corner u<0 (A_W≥2, |fλδA|≤1/32), so Dλ=2 there, not another zero. This is not a proof of reflection positivity in Euclidean time.

Near zero pre-normalized r²=1+O(|p|⁸) because it agrees in the above orders with the original unitary W4 symbol and b=O(p). The normalization therefore does not change either target jet. On each exact axis input Wilson already has r=1 and δA=δB=0, so Dλ preserves the entire axis. Flat complex-strip analyticity follows in some strip by compactness of the Brillouin zone, denominators separated from zero on the real domain, and the square-root branch near the positive real interval. No strip width or curved locality claim is supplied.

The scalar factor is a one-dimensional analytic function of r², e.g. the explicit convergent binomial series
```
r^(-1) = (1/8) Σ_(k≥0) [binom(2k,k)/4^k] (1−r²/64)^k.
```
For truncation at k=M use x=1−r²/64∈[0,1−729/65536], then absolute tail ≤x^(M+1)/(8(1−x)). Finite scalar polynomial truncations preserve scalar nonnegativity by under-normalizing, but are not exact GW; the algebraic square root or infinite limit is required for that statement. Seed is rational in cos/sin and the normalized family is analytic, not a finite supported stencil.

Replay python3 -B -S packet/verify.py. Exact rational checks on representative phase tuples, scalar gap bounds, axes, corners and binomial coefficients; no native gauge-law computation.
