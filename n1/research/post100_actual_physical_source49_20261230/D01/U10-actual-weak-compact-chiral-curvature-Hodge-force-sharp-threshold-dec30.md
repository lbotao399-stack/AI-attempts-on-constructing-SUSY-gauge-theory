# Actual weak compact-patch chiral curvature force coercivity at the sharp continuum self-dual threshold

Signed /root/d01_low. Research-only. Uses actual a5b74630 Bianchi/Hodge/force source, a994a184 four-filter source, c97ba659 midpoint orbital source and 07aeff5d orthogonal potential estimate, independently U10 accepted. This is deterministic gauge curvature coercivity, NOT a statement about charged source prevalence, arbitrary fixed-cap collar configurations, or physical pressure. All norms here sum original lattice sites with unit spacing; Lie vector convention is the adjoint half-chord r, fundamental plaquette action r²/8+O(r⁴), not the adjoint action.

## 1. Actual weak compact class

Consider any sequence of actual periodic gauge arrays on patches with flat exterior in a common lifted gauge, and actual compactly supported half-chord twoform B with components B_ij=ad(k(U_ij)) represented as real three-vectors. The patch admits zero extension in the covering lattice, with the true boundary covariant gradient (not an artificial free boundary). Put δ=max |B_ij|→0, T=||B||₂²≤C, G²=Σ_i||(S_i−1)B||², and F the actual fundamental Wilson force of b658. Assume G>0. Suppose along a proposed counterexample ||F||/G→0. Exact a5b gives G²≤4||F||²+(4δ+6.10δ²)T, so G→0. Diamagnetism and the fixed compact lattice Sobolev estimate give ||B||₄²≤C G²: no torus constant mode. The support need not have fixed number of sites.

Set D_i=S_i−1, J_i=D_i†D_i, C_i=(S_i−S_i†)/2=D_i+J_i/2, and d_S=Σ exterior_i D_i, d_c=Σ exterior_i C_i. The actual Bianchi product equation gives ||d_S B||≤C||B||₄²; exact d_S†B=ad(F). In the a5b Weitzenbock identity, each error on B is a finite product of a true transported curvature matrix times a true transported B. Therefore ||R B||≤C||B||₄² by Hölder and fixed incidence. Since d_S,d_S† are bounded, ||Δ_S B||≤C(||F||+||B||₄²) where Δ_S=Σ J_i.

Apply c97's orbital commutator inequality on the form array itself (no spinor Clifford term): Σ_i||J_i B||²≤||Δ_S B||²+Cδ G²+C Σ_{i<j}||[S_i,S_j]B||². The actual commutator term is ≤C||B||₄⁴. Thus Σ||J_i B||²=o(G²). In particular
    ||d_c B||+||d_c†B||=o(G).
The site Hodge star commutes with the shifts; for centered C_i anti-Hermitian the exact exterior identities relate d_c * to ±*d_c† and d_c† * to ±*d_c. Consequently both actual chiral forms B^σ=(B+σ*B)/2 satisfy
    ||d_c B^σ||+||d_c†B^σ||=o(G).
No nilpotence of the nonflat covariant exterior derivative is used. Write G_σ²=Σ_i||D_i B^σ||², with G_+²+G_-²=G². Exact scalar unitary identity gives Σ||C_i B^σ||²=G_σ²−¼Σ||J_i B^σ||².

## 2. Centered curvature form and sharp spin-one cubic constant

Let J_ij^form=exterior_i contraction_j−exterior_j contraction_i, skew of norm one on twoforms. Exterior CAR gives the exact centered Hodge identity
    d_c†d_c+d_cd_c†=−Σ C_i²−Σ_{i<j} J_ij^form[C_i,C_j].
Expand [C_i,C_j]=¼Σ_{ε,η=±1} εη [S_i^ε,S_j^η]. On each true midpoint loop use c97's B_loop R, and reverse orientation R'=R†, B'=R†B R. Multiplying by the constant skew J^form gives a Hermitian form times the midpoint shifts. The signed two-end polarization replaces it by the average endpoint form with error bounded by Cδ times the sum of diagonal shift displacements squared. A diagonal displacement is a combination of two true one-step differences, with bounded multiplicity, so total error ≤Cδ G². The sign convention for the loop changes the sign of the cubic below, not its absolute bound.

The resulting literal centered curvature is the same four-corner transported half-chord average of a994. Its ℓ² difference from B (with corresponding sign) is ≤C G by the a994 high-filter estimate. Thus replacing this local curvature by the literal B in its pairing against X=B^σ costs at most C G ||X||₄²=o(G²). The centered identity yields
    G_σ² ≤ |Σ_x <B^σ, Σ_{i<j} J_ij^form ⊗ B_ij^cross B^σ>|+o(G²).
Here B_ij^cross is the real 3×3 cross product matrix in adjoint coordinates, with norm |B_ij|; there is NO extra fundamental-to-adjoint factor.

At each site choose orthonormal chiral basis (E23+σ E14)/√2, (E31+σ E24)/√2, (E12+σ E34)/√2. The form generator J23 is minus the axis-1 cross product on the coefficient triple, and J14 is minus σ times that same cross product (and cyclic versions). Hence the local contraction, up to an overall sign, is 6√2 det(b1,b2,b3), where the b's are the three Lie vectors of B^σ. The other chirality cancels exactly in this restriction. AM–GM gives |det|≤(|b1|²+|b2|²+|b3|²)^(3/2)/(3√3). Therefore
    G_σ² ≤ 2√(2/3) Σ_x |B^σ(x)|³+o(G²).                     (1)

## 3. Sharp compact Sobolev absorption

Use the actual lattice orthogonal low/high Fourier potential estimate 07aeff on the scalar modulus |B^σ|, with V=|B^σ|, θ=δ^(1/4) (constant factors in ||B^σ||∞ harmless). Low rectangular frequency lies below Nyquist for the fourth power, continuum Talenti C_S=3/(4π√6), and high kinetic min 4sin²(θ/2). The combined coefficient, not its square or an extra factor two, is
    C_S(θ/[2 sin(θ/2)])² ||B^σ||₂ + ||B^σ||∞/[4sin²(θ/2)]
    = C_S ||B^σ||₂ + o(1).
The scalar gradient is ≤G_σ by diamagnetism. Multiply by the exact coefficient in (1); 2√(2/3) C_S=1/(2π). Therefore
    (1−||B^σ||₂/(2π)+o(1)) G_σ² ≤ o(G²).
If both chiral norms ≤2π−fixed positive margin, summing over σ gives a contradiction. Equivalently on the declared weak compact bounded-action sequence and uniform chiral margin there is positive gauge-force coercivity ||F||≥cG for sufficiently late members. For a violating sequence at least one chirality must have limsup norm ≥2π, independently of its support size.

If one additionally supplies the genuinely measured balance ||B^+||₂²−||B^-||₂²=o(1), this gives coercivity for fundamental plaquette energy <π²−fixed margin (T≤8E+o(1)); indeed each squared chirality then ≤4π²−margin. Such a balance is not inferred merely from index zero without a discrete-to-continuum Chern comparison with sufficiently sharp error. The original exact Yuan reconstruction/index bridge gives an auxiliary smooth connection and uniform curvature bound, but a strong leading cochain consistency estimate at this weak compact scale is still needed to prove balance from that index. No claim that the force failure event is negligible, no Fisher relative normalization, and no actual index-zero sector probability are proved here.
