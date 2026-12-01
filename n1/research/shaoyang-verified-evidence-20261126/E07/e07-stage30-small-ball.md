# E07 finite-torus local stability supplier

Local independent calculation by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. Same pinned Stage30 source as `e07-stage30-pointwise.md`: 3⁴ thermal torus, 972 fine coordinates, coisometric increasing-axis corner forest, clover row and one-internal-pair cubic. This is a deterministic ball estimate for that fixed finite geometry, not a Haar integral, coverage of general compact fields, nor a cutoff-/volume-uniform physical assertion.

## Holonomy and common inverse bound

Take the exact compact field ball `max_e ||U_e-I||_op≤r=1/100` in the fundamental representation, with all original links independent within this condition. The corresponding real adjoint operator difference is ≤2r (compare unitary conjugations in the traceless Hilbert–Schmidt norm). Each undressed temporal product of three adjoint links has distance ≤6r from I by telescoping, so the absolute principal eigenphase is ≤2 asin(3r). The fixed thermal seam multiplies that product by −1; the lowest temporal Wilson-Laplacian contribution on this column is at least

    1-cos((pi-2asin(3r))/3).

This follows by taking the third roots of the signed unitary holonomy eigenvalues; the other directional Wilson Laplacians are positive. At |m|≤1/2592 the total real-part lower bound exceeds 47/100: asin(.03)<.031 from sin t≥t−t³/6, and cosine is 1-Lipschitz. Thus both original D_W and lifted L=D_W+Q†Q have inverse norm bounded by M=100/47. Coisometric Q does not weaken the lower bound. The skew Majorana normalization and quaternionic reality give a positive fixed-gauge normalized Pfaffian on this ball by accretive homotopy to I. Neither positivity nor the temporal gap is asserted outside the ball.

## Deterministic Lipschitz bounds

For U,V both in the above ball let `d=max_e ||U_e-V_e||_op`. All following norms are operator norms. For each Wilson direction, the two complementary spin projectors commute with the partial color shifts and have orthogonal ranges, so the signed input/output forward and reverse differences together cost at most 2d. Four directions give ||ΔD||≤8d. Q's path lengths are K=x₀+x₁+x₂+x₃ for x_i uniform in {0,1,2}; E K²=56/3. Each length-K ordered path has cost 2Kd by telescoping. Row norm by Cauchy–Schwarz and exact 1/9 forest normalization gives ||ΔQ||≤2√(56/3)d≤(26/3)d. Since Q is a coisometry at both fields, ||ΔL||≤(76/3)d. Resolvent differences and unitary spin C⁻¹ give
`||Δ (D^-1 C^-1)||≤8M²d` and `||Δ (L^-1 C^-1)||≤(76/3)M²d`.

A clover spinor row F_x has six planes. In each plane the clover matrix costs ≤4d by telescoping forward and reverse products of length four in the factor 1/8 sum of four plaquettes. Converting the SU(2) coefficient vector in T_a=-iσ_a/2 costs two, so ||ΔF_x||≤48d and ||F_x||≤48r. A projection to any chosen spinor polarization can only reduce the bound.

For the one-internal-pair row ell use the exact expression in `e07-signed-curvature-extraction.md`. Each of the 24 direction/color/endpoint labels has a b with ||b||=1, and a skew T of size 24 with ||T||≤1: its two off-diagonal blocks each have a spin projector and an adjoint generator of unit-length color vector. Under variation, the outgoing T changes by at most 2d through its link, and the incoming T changes by at most 4d through both its link and the rotated color basis label. The two open Wick terms `K_sub (T−T^T)` together cost at most twice the corresponding covariance-times-T difference. The internal trace term costs at most 24 times by the Frobenius inequality; this keeps its true sign in the integrand and only takes an absolute bound for stability. After summing the 12 outgoing and 12 incoming labels,

    ||ell(U)−ell(V)|| ≤ g² (26/4)[24 M² (76/3)+72 M] d
                     < 18887 g² d.

Since ell(I)=0 by the exact flat internal-color cancellation, ||ell||≤18887 g²r. The actor and comparator are pointwise normalized two-source tensors (C_B=ell,D_W^{-1}C^{-1}F_y^T) and (C_F=F_x,D_W^{-1}C^{-1}F_y^T) at fixed gauge, equivalent to the fine-plus-coarse recursion verified by direct augmented Pfaffian. Product variation with the exact constants above gives

    ||C_F(U)−C_F(V)|| < 107 d,
    ||C_B(U)−C_B(V)|| < 41860 g² d,
    ||C_F(U)|| < 0.491,
    ||C_B(U)|| < 193 g².

These bounds control the tensors or any fixed unit-norm linear entry, **not** the ratio C_B/C_F without an independently certified nonzero margin. For a ball of radius ρ about a chosen center, one sufficient comparator test is `|C_F(U_center)[i,j]|−107 ρ>0`. A similar pointwise lower bound applies to an integrated denominator only with its fixed signed weights and relevant phase/domain assumption; identity itself has F=0. Crude constants are suitable for a rigorous enclosure but coverage of a useful region with tight errors is a separate conditioning issue.

## Optional true-integrand enclosure

Let N(U)=Pf(CD_W(U))/Pf(C) with its actual positive orientation on this ball. Interpolate the two matrices linearly; accretivity, skewness after C, and the fixed quaternionic reality are preserved through interpolation even though it need not be a field path. The derivative of log N is 1/2 Tr(D^-1 ΔD), so
`|log(N(V)/N(U))| < 8273 d` from dimension 972. The true positive gauge weight on this ball includes exp(−S_W/g²), where the 486 positive plaquette terms have total variation ≤7776d by telescoping and trace norm. Consequently the relative effect on that physical unnormalized weight is bounded by exp[(8273+7776/g²)d]−1. Together with the tensor Lipschitz inequality, this gives a deterministic error per ball against its chosen center for an actual integration scheme. Such a scheme would still need rigorously evaluated product-Haar cell masses, floating-arithmetic enclosures, and a separately controlled complement; none is supplied by this local estimate.

Run `OPENBLAS_NUM_THREADS=1 python3 e07_stage30_small_ball.py` to reproduce rational constants (including a checked Taylor bound on sine and exact forest moments) and verify their compatibility with two explicit negative-mass fields in the ball. The deterministic bounds are not empirical estimates of size.
