# Actual anchored-to-midpoint BM product: exact separated center homotopy on full unclosed inputs

This proves that the symmetric midpoint and the previously anchored physical separated binary BM constructions have the SAME finite engineering-preserving Hom chain-map class under the original selected physical source hypotheses, including unclosed inputs and the exact scalar convention. It does not claim a chosen representative has the desired relative weak coefficients; it makes a coherent midpoint comparison gauge legitimate without appealing to commutativity on cohomology alone.

Primary input: earlier actual unclosed binary BM filtered Hom-map proof, original Symmetry/Expansion point and fixed detector estimates, exact reflected {q,H_i}=∂_{bar z_i}, translated derivatives commuting q, same selected physical state and uncentered unit. Work on one fixed finite input subcomplex E_A⊗E_B with all adjacent variations, finite output block and primitive engineering shifts as in that proof. All form conventions below are explicit; orientation of K is the original residue-normalized BM orientation.

## 1. A center-changing exact geometric Hom identity

For u≠0 define F_θ(A,B;u)=A(z+θu) B(z+(θ−1)u), 0≤θ≤1. θ=0,1 are anchored endpoints, θ=1/2 midpoint; separation always |u|. Let d_in be the exact graded input tensor differential. For homogeneous A use the separated odd maps
 
  L_j^θ(A,B)=θ(H_j A)B+(θ−1)(−1)^|A| A(H_j B),
  T_j^θ(A,B)=(H_j A)B+(−1)^|A| A(H_j B),

evaluated at the displayed points. Then directly by the separated Ward rule

  ∂_{bar u_j} F_θ = q L_j^θ + L_j^θ d_in,
  ∂_{bar z_j} F_θ = q T_j^θ + T_j^θ d_in.

Both input variations are retained: the q on the other input cancels the corresponding tensor differential term with opposite Grassmann signs. No coinciding operators or arbitrary moving local coefficients used.

Write K = k (bar u1 dbar u2−bar u2 dbar u1) ∧ du1 ∧ du2 / |u|^4 with the original constant k. There are explicit smooth two-forms on punctured C²
  η1 = k (bar u2/|u|²) du1∧du2,
  η2 = −k (bar u1/|u|²) du1∧du2,
with **dη_i = u_i K**. Differentiate directly: for η1 the dbar coefficients are (−u1 bar u2, u1 bar u1)/|u|^4; for η2 (−u2 bar u2,u2 bar u1)/|u|^4. The holomorphic differential wedges du1∧du2 to zero. Thus the first holomorphic moment of BM kernel is an exact exterior form, not assumed to vanish only for closed fields.

C_{θ,r}=∫_{S_r} K F_θ. Real center derivative is
  dC_{θ,r}/dθ = Σ_i ∫_{S_r} K [u_i ∂_{z_i}F_θ + bar u_i ∂_{bar z_i}F_θ].

For the first term, use dη_i=u_i K; the sphere is closed and d(η_i G)=dη_i G+η_i∧dG (degree2 even). Holomorphic dG term wedges zero, hence
  ∫_{S_r} u_i K ∂_{z_i}F_θ
    = −Σ_j∫_{S_r} η_i∧dbar u_j ∂_{z_i}∂_{bar u_j}F_θ
    = (q H_{i,θ,r}^{hol}+H_{i,θ,r}^{hol} d_in),
  H_{i,θ,r}^{hol}= −Σ_j∫_{S_r} η_i∧dbar u_j ∂_{z_i} L_j^θ.

For the second term define H_{i,θ,r}^{anti}=∫_{S_r} K bar u_i T_i^θ; same Ward gives its Hom boundary. All form integrations in the last formulas are explicitly the scalar coefficient functionals applied to the operator maps, so q acts on the integrated coefficient (no additional exterior parity convention inserted after integration). The written tensor signs are the full Hom signs, primitives odd of degree−1.

Integrate θ over [θ0,θ1] on the separated sphere to obtain the exact map identity
  C_{θ1,r}−C_{θ0,r}=q J_{θ0,θ1;r}+J_{θ0,θ1;r} d_in,
  J=∫_{θ0}^{θ1} Σ_i(H_i^hol+H_i^anti)dθ.
No small-r limit, no derivative of an expansion remainder, no abstract inference from equality on closed cohomologies.

## 2. Engineering-preserving actual finite local extraction

For tensor engineering total w, extract P_{θ,r} at output through w as original BM Hom proof. Both points stay within r of center with separation r uniformly in θ∈[0,1], so all fixed detector/point expansion margins and direction bounds are uniform. Extract J at primitive order through w−1/2 on the common fixed shifted output block.

The anti term has descendant input engineering w+1/2, measure K·bar u_i gives one explicit power r; original coefficient error exponent (w−1/2)+1−(w+1/2)−ε=−ε plus r yields O(r^{1−ε}). The holomorphic term has descendant and one true point/profile derivative, input w+3/2, while η_i∧dbar u_j scales as r² (η_i scales r, dbar adds one r). Exponent (w−1/2)+1−(w+3/2)−ε=−1−ε plus r² again O(r^{1−ε}). The exact point derivative is the original physical translation on fields, not an unbounded differentiation of a coefficient error; its own independent finite Expansion estimate is used. For q of the primitive first move q onto fixed exterior tests, and use the corresponding shifted input/output engineering assignments. Compact equivariant Hom projection onto the correct n/charge/spin shifts can be applied to the entire identity, just as in original binary Hom proof. Terms with differing lower input orders are extracted at their actual assignments.

It follows in the fixed full engineering-filtered Hom norm that
  P_{θ1,r}−P_{θ0,r} − ∂ J^{local}_{θ0,θ1;r}=O(r^{1−ε}),
where ∂G=qG+Gd_in for odd G. The primitive itself may grow; unnecessary to bound it. Apply the fixed finite Hom-cohomology projection to kill the entire ∂ image, then use the original annular proof of Hom-class convergence separately for each θ. The two limits are the **same filtered Hom class**, not merely the same induced product on cohomology in an unfiltered vector space. Thus on this finite exact physical domain two chosen exact chain-map representatives can differ by ∂G for an actual primitive meeting the shifted engineering bound. Unit slots may as before be normalized identically from the centered/uncentered split; no relative unit claim is needed. The prior coherent binary/ternary Hom gauge transformation can be used to move H/K and any curved Massey product together if changing the product representative.

This makes the ordinary symmetric midpoint SC zero a legitimate target convention for an actual same-history cochain comparison. It does NOT prove that a chosen exact representative coincides with the raw normalized midpoint coefficient through first weak order, or that the physical H_C/H_Y geometric first terms have the corresponding formal values. Exact Hom class equivalence alone allows large or weakly divergent primitive in the I_l moving normalization; no o(t) gauge comparison is inferred. No raw Q2, 15/4, NP coefficient, full ring or score.
