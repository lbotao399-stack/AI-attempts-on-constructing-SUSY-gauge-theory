# Adjoint overlap C01: all-admitted gap for the actual first physical blocking

Input main a905311353a44b5a1f2ada90d032f6bf88018248; score map unchanged. This is a candidate C01 proof packet requiring independent review. It does not cover C02/C03 locality/source estimates or the physical Dirac gap.

## Exact operator, fields and domain

Use the complete adjoint overlap route, not a doubled or chiral-projected spinor. In donor notation A=H0=−I+Σ_μ[lap_μ+γ_μ diff_μ], H=chir A, D=(I+chir sign H)/2, and D_m=mI+(1−m)D. The established closed plaquette support has adjoint cap 1/60, |H|≥1/√2 and ||H||≤13, on every volume. The complete AP time seam remains in A; the fundamental gauge links are periodic. The gauge-fiber integral uses all normalized Haar fibers (even rough coarse outputs); physically weighted coefficients outside the original closed support are zero exactly, not a discarded region. On the closed support there is no exceptional region for the inverse estimate. The result applies to the refining sequence of the published physical block: first lattice periods divisible by three, final periods at least two, final temporal period even.

In each 3X+{0,1,2}^4 cell the published Q gives weight 1/9 to each of 81 complete spinors transported to the root by the increasing-coordinate path. With orthogonal adjoint transports, QQ*=I, and the transported constant projection is Q*Q. The mean Qλ/√3 is exactly the dimensionless first physical smoothing at spacing 3a: 1/(9√3)=3^(3/2)/81. The existing normalized precision-3C auxiliary Gaussian has 3^(-6V_c) prefactor and plus exponent. Expanding 3(χ−Qλ/√3)^TC(χ−Qλ/√3)/2 adds λ^TC Q*Q λ/2, since Q is real and spin-trivial. Thus the actual full fine Gaussian at fixed χ has matrix C B_m with B_m=D_m+Q*Q. This is dimension reducing: rank Q=12V_c, while B_m acts on 12·81V_c coordinates. The normalization and all Grassmann sources remain untouched.

## Whole-support graph inequality in the actual path frames

Write ψ in local transported coordinates ϕ_x=P_x ψ_x using precisely the ordered path P_x of Q, without assuming a global flat gauge. For an internal edge x→x+e_j the transformed link is P_xU_j(x)P_(x+e_j)^−1. Compare the two paths: append one j-step to the path from the root to x, then commute that final step left past the higher-axis segments to put it in coordinate order. There are Σ_(k>j) x_k≤2(4−j) swaps. Each is one unit plaquette conjugate in the actual adjoint representation and contributes at most 1/60 in operator norm; the other transports are unitary, so this holds by telescoping without curvature commutativity. Internal cell edges never cross the AP seam. The difference of the direct-sum internal covariant and ordinary gradients is bounded by
  (sqrt(6²+4²+2²)/60)||ψ|| < ||ψ||/8.
Indeed in each direction every receiving vertex occurs at most once among the selected internal edges, so the squared norm sums to at most the per-direction squared uniform error times ||ψ||². The inherited seam and intercell edges are not removed from the Wilson operator; they only increase its real-part quadratic form.

The exact ordinary 3-site Neumann path Laplacian has eigenvalues 0,1,3; tensor addition in four directions gives first nonzero value 1. For each cell the constant-mode norm is ||Qψ|| on that cell, because the normalized constant vector has entry 1/9. Summing cells gives
  ||∇_U ψ|| ≥ sqrt(||ψ||²−||Qψ||²)−||ψ||/8,          (1)
where ∇_U is the global direct sum of fine unitary forward differences. With W=Σ_μlap_μ=∇_U*∇_U/2, for ||ψ||=1 and ||Qψ||≤1/4 one has ||∇_Uψ|| ≥√15/4−1/8>5/6 and hence ⟨W⟩>25/72. The latter exact comparison follows from 15/16> (23/24)^2. On ker Q itself one has the stronger ⟨W⟩≥49/128. The graph estimate and all constants are independent of volume and of the coarse outcome, including nontrivial holonomies and topology.

## Transfer of Wilson stiffness to the physical overlap and lift

Let S=|A|=|H|. By H²=A* A and selfadjointness of H, V=chir sign H=A S^−1 is unitary. Hence D=(I+V)/2 is normal with Re D=D*D=DD* and ||D||≤1. Also Re A=W−I, because γ_μ commutes with diff_μ and diff_μ is skew-adjoint. For every unit ψ,
  ⟨W⟩ = 1−⟨ψ,Sψ⟩ + 2 Re⟨D*ψ,Sψ⟩
       ≤ 1−1/√2 + 26||Dψ|| < 3/10 + 26||Dψ||.     (2)
Nothing in this comparison commutes S with D. For ||Qψ||≤1/4, (1) and (2) give ||Dψ||> (25/72−3/10)/26 =17/9360>1/600. For ||Qψ||>1/4 the lift already contributes more than 1/16 to the real part. For every m≥0, Re⟨ψ,D_mψ⟩=||Dψ||²+m(1−||Dψ||²)≥||Dψ||². Consequently
  Re B_m = Re B_m* ≥ (1/360000) I,     ||B_m^−1||, ||(B_m*)^−1|| ≤ 360000.
The lower bound implies both lower singular-value bounds directly by Cauchy–Schwarz; finite equal domain/codomain gives invertibility. These also bound the inverse of the actual skew Majorana coefficient C B_m and its adjoint, because C is unitary. Likewise the compressed D_m on ker Q and its adjoint are uniformly invertible there, if a hard-fluctuation formulation is used; it is not substituted for the actual full Gaussian above. One may also extend the full and compressed bounds to m≥−1/720000 with 720000 by ||I−D||≤1, without making a negative-mass signed normalization claim. The c=1/360000 bound for m≥0 is valid also at m=0; it does not assume D itself invertible. No subtraction or chart reweighting is used.

## Scope / references

All three C01 criteria are addressed: uniform full operator and adjoint, whole actual support with weighted zero extension outside it, and precise physical factor three and averaging. Sources: n1/milestones/catalog.md C01; n1/research/overlap_adjoint_20261205/{uv20_exact_blocking,gauge_weight,measure_and_chiral}.md at input main. Donor pin 986dd35e0c0c930b90b0cd5886fb066ff7126be0: YM/CF/Operator/Gap.lean for H0, lap_factor, H_square, gap and bounded, and YM/CF/Lattice/Overlap.lean for exact D. No continuum statement, all-step locality or trajectory claim.

## Optional sharpening of the inherited norm constant

The proof needs only the inherited bound 13, but the literal donor A has ||A||≤7: write inc_j=I−P_j^-T_j−P_j^+T_j*, with P_j^±=(I±γ_j)/2. The two spin projectors reduce T_j. Thus P_j^-T_j+P_j^+T_j* is unitary (its cross terms vanish), and A=3I minus a sum of four unitaries. If ||Qψ||≤1/16, then sqrt(1−||Qψ||²)>127/128 and (1) gives ⟨W⟩>12321/32768>3/8. Since 1/√2>707/1000, use (2) with 14 in place of 26, yielding ||Dψ||>(3/8−293/1000)/14=41/7000>1/171. Otherwise ||Qψ||²>1/256. This gives the sharper uniform inverse bound 171²=29241, still for both full and adjoint operators, without any physical gap assumption.

