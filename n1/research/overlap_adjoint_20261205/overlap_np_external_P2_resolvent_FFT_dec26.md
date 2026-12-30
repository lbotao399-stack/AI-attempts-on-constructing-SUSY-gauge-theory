# AP-FFT resolvent quadrature for the ordered external overlap sign second derivative

26 December 2026 UTC. Operator Li Botao; OpenAI Dot. Research-only algorithm and finite regression. It accelerates the external F0 P2 F0 Wick component of the toron-fixed formal lattice K–S coefficient. It does not supply the full interacting path integral or physically matched continuum coefficient. Inputs: exact donor mass-one Wilson kernel H=Γ(W−1), overlap D=(I+Γ sign H)/2; previous deterministic Wick code and general/momentum notes in #946. Use the same literal centered field-order C^{-1} convention, periodic nonzero transverse gauge Gaussian, all-axis AP spin.

## 1. Resolvent representation to avoid dense spin eigenbasis

The ordered coefficient of sign(H+gH1+g²H2) in the free gapped expansion is

    S1(u)=−(1/π)∫_{R} R_t H_u R_t dt,
    S2(v,u)=(1/π)∫_{R}[R_t H_v R_t H_u R_t−R_t H2(v,u) R_t]dt,
    R_t=(H−it)^−1.

The symmetric resolvent integral of R itself gives sign H by spectral diagonalization; the odd imaginary part cancels. Its first and second differentiated integrals are absolutely norm-convergent on finite lattice because H0 has a gap and the resolvent products decay at least t^-2. The order v then u is deliberate (the two external Gaussian Wick/color pairings in the previous calculation supply their own factors; H2(v,u) is the ordered Taylor coefficient, no additional factor 2). These formulas are exact alternatives to the divided differences of H in a dense free eigenbasis.

Substitute t=tan θ, θ∈(−π/2,π/2), and write M(θ)=(H cosθ−i sinθ)^−1. The transformed integrands have no endpoint singularity:

    S1(u)=−(1/π)∫ M H_u M dθ,
    S2(v,u)=(1/π)∫[cosθ M H_v M H_u M−M H2(v,u)M]dθ.

Both analytic integrands are π-periodic (M flips sign upon θ+π, as does cosθ). On every real θ, ||M||≤1 because all free H eigenvalues lie in ±[1,7]. For θ=x+iy, |y|≤δ=.1, scalar denominator for a real eigenvalue h is

    h cosθ−i sinθ = (h cosh y+sinh y)cos x −i(h sinh y+cosh y)sin x.

The absolute values of both scalar coefficients are bounded below uniformly: first ≥exp(−δ)>.9, second ≥cosh δ−7 sinh δ>.29 (e.g. sinh .1<.101); hence ||M||<4 throughout this strip, independently of V. The π-periodic analytic Fourier coefficients of the first and second integrands are bounded in operator norm by Mδ exp(−2δ|k|), with Mδ≤16||H_u|| or Mδ≤65||H_v||||H_u||+16||H2|| respectively. Thus the midpoint periodic trapezoid Nq node average has *exact arithmetic quadrature error* at most 2Mδ/(exp(.2 Nq)−1). This follows by moving the periodic Fourier integral to the strip edge and summing coefficients at integer multiples of Nq (midpoint phases do not change the bound). This bound concerns quadrature analytic error, not floating rounding. Free inverse D0 factors can amplify with N; their actual norm is effectively calculable from free momentum blocks, so choose Nq growing logarithmically with any desired polynomial N accuracy. In fixed lattice tests Nq=128 already high accuracy, Nq=256 offers ample analytic margin.

## 2. AP FFT and ordered external term

The exact free H(p)=Γ[(3−∑cos p)I+i∑γ_μ sin p_μ] with p_μ=(2n_μ+1)π/N_μ is a 4×4 spin block, H(p)^2=ω(p)^2 I. Hence M(p,θ)=(cosθ H(p)+i sinθ I)/(ω² cos²θ+sin²θ). D0(p)=(I+Γ H(p)/ω)/2 and its inverse are literal half-overlap matrices. Multiplication of free operators uses a periodic FFT after removing the fixed AP twist e^{iπ∑ x_μ/N_μ}; multiply it back on inverse FFT. The H_u and H2(v,u) directional link operators are nearest-neighbor spin stencils with the full AP seam sign. H_u is spin anti-Hermitian (the corresponding adjoint color matrix is anti-Hermitian too); the even H2 uses v*u/2 and unswitched backward sign. This exactly matches the previous ordered color-block formula, tested in the dense replay.

For each external pair u=Γ_gauge L_x and v=Γ_gauge L_y (Gamma_gauge here real transverse covariance, not spin chirality), build it by the periodic Fourier covariance (I−w w†/|w|²)/|w|² on nonzero gauge modes w_μ=1−e^{ikμ}; harmonic mode set zero. Use free I=D0^-1, D1=Γ S1/2, D2=Γ S2/2. The ordered centered P2 contribution equals (I D2(v,u) I−I D1(v) I D1(u) I) C^-1, where field-order sign is already fixed (the leading P=−(D^-1−I)C^-1). Apply these to the four spin columns C^-1δ_y and read at x; no full dense second-derivative matrix. Per quadrature node a handful of FFTs and local link multiplies, O(V log V) operations, O(V) working memory (or O(Nq V) to precompute all free M, with fixed Nq). The double D1 product is sequential, not a nested quadrature, so same order. Finite number of six-plane external pair stencils (at most 36) and fixed color factors. Internal P2 vacuum-contraction and other Wick terms still use their own independent momentum sums and normalization factors; this does not accelerate them automatically.

## 3. Executed regression

Standalone check_overlap_np_external_P2_resolvent_dec26.py, use `OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 python3 -I -B -W error ... --check --quad 128` on 2³×4 odd-time separation. Actual computed ordered external contribution −0.00025936475083320235+2.41e−20i, consistent with earlier exact Wick/dense value −0.0002593647508332017, absolute residual6.51e−19. This is double precision agreement, not interval arithmetic. The improved algorithm works with periodic gauge harmonic removal only; it is not a removal of gauge torons in the actual dynamical law. No physical continuum or neutral quantum coefficient inferred.

Actual additional FFT evaluations, Nquad128: isotropic 4⁴ separation2 external ordered component −2.2481539935789486e−05+1.4753e−21i, independently matched the complete scalable Wick calculation at −2.2481539935789483e−05. 6⁴ separation2 external ordered component −4.1293012787793745e−05−1.2899e−20i. These are components, not full coefficients. Independent audit confirms analytic strip, signs and AP Fourier, random directions and four RHS dense divided difference relative errors quad64 S1 5.96e−13/S2 3.51e−12, quad128 2.13e−15/2.46e−15. Quadrature error remains distinct from floating rounding and residual physical matching.
