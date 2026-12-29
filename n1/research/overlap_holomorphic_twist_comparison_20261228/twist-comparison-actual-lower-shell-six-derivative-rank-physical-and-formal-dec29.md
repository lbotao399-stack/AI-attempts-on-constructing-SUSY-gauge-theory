# Six matching nonzero first obstruction columns from the actual separated shell (Dec29)

This is a new finite associated-grade rank comparison on the original selected overlap field complex, conditional exactly on First/Product and Scale #1103. It is about an explicit four-odd product chamber, not the earlier one-odd ranks, raw qP, raw Q2, or a complete semi-chiral ring theorem.

Pins: First 7e2782608c928f42c08c2967ecef9a8501b63f94 §§2–4 and (5),(6), Product c149eb433c5be3426445a436f9a94a9a0183cce2 §1, #1103 Scale a8e936ba958e9a57c6089f5ed8b5c42708b9c89d (D1). Take fixed L>=8; S=x_1·x_2, J_i=x_i·b, B=b·b, C=p2 J1-p1 J2. Use the actual associated beta grades, common compact spin representation, normalization and separate assigned output/source matrices. The physical reduced charge T_l has T_l²=0 and T_l/(-zeta_l)→delta; T_l S=0, T_l B=gamma_l C, T_l J_i=alpha_l p_i S. The original |gamma_l|≳M^{-4epsilon}, gamma_l/alpha_l→2 imply the physical shell comparison r=-1/2 from the actual same Ward. No quantitative weak-g scale needed for the rank statement.

## 1. Three bounded closed-at-smaller-scale source products

Let V_jk=S p_j p_k S for the three symmetric pairs (1,1),(1,2),(2,2). They have (N,r,h)=(6,4,0); opposite spin 1. They are delta-cocycles (delta S=0 and delta commutes translations on invariants). Choose the moving V_jk,l as the actual bounded reduced separated product of S_l and the exact physical commuting translations of S_l. If necessary project to the single associated grade; T preserves the filtration and these assignments. By First (5),(6) and T S=0, we have T_l V_jk,l=O(M^{-1+5epsilon}) and V_jk,l→V_jk in the finite norm. This error is o(|gamma_l|), since epsilon=1/100. Repeated bounded products and translations use the fixed input and output matrices from the same First proof; no arbitrary operator chosen to fit a target.

Define the six actual source columns L_ijk,l=H_i,l(B_l,V_jk,l)/u, where u is the original B shell free normalization from Product §1. Each lies at assigned (N,r)=(7,3) (shell lowers N by 3 and odd integer count by 1 in this B operation). Free limits are A_i V_jk, A_i c=z_i b. The output after T_l has (N,r)=(7,4); lower N−4 possibilities of these fixed labels have no nonzero invariant source/recipient. By the actual shell Ward,
    T_l L_ijk,l = -(gamma_l/u) H_i,l(C_l,V_jk,l)
                 - H_i,l(B_l,T_l V_jk,l)/u
                 + O(M^{-1+5epsilon}).
The second term is o(gamma_l) because its bounded varied matrix acts on the actual small source. Since H_i(C,-)/u→r v_i with v_1=p2, v_2=-p1, r=-1/2, obtain
    T_l L_ijk,l / alpha_l → v_i V_jk .
This is six injective actual column limits in the precise same original physical alpha_l units, not a numerical fit, and no use of a high unnormalized perturbative Feynman integral.

## 2. Exact rank and physical cohomology upper bound

On the common commuting color axis (unit vector), write x=c_1,y=c_2,u=c_11,z=c_12,v=c_22. Then V_11=2xyuz, V_12=xyuv, V_22=2xyzv in the exterior algebra. The six vectors p_i V_jk have independent coefficients: their weights give dimensions 1,2,2,1 and the two intermediate pairs exhibit distinct third-derivative monomials. The exact independent checker explicitly computes all six expansions and rank 6 (also the source rank 3). Every delta boundary on the full relative invariant algebra restricts to zero on this common color axis, because every Lie bracket vanishes there. Hence these six classes are independent modulo im(delta) on the N=7,r=4 relative grade. They are delta-closed by the invariant translation rule.

Append these actual six incoming T_l columns divided by alpha_l to the old independent incoming ordinary delta columns divided by -zeta_l. Their limiting images modulo the old delta columns are independent, so the actual incoming rank is >= rank(delta_in)+6 eventually by ordinary continuity of a finite minor. The outgoing rank is >=rank(delta_out) by the old comparison. Exact T_l²=0 therefore gives
    dim H(T_l;N=7,r=4) <= dim H(delta;N=7,r=4) - 6
on the specified associated grade. Compact opposite spin splits the six representation as spin3/2 plus spin1/2. The result does not claim each literal derivative is exactly T_l-exact in fixed physical coordinates, or that this exhausts all cohomology in that grade.

## 3. Independent formal d1 counterpart with the same source expression

The free shell A_i is an odd derivation, anticommutes with delta by First §4, and is defined purely on relative jets with zero constant c. Importantly it does NOT commute with translations: [A_i,p_j]=delta_ij L, where L c_A=b_A, L b_A=0; [L,p_j]=0. Directly A_i S=J_2 or -J_1, and L S=b_1·x_2-x_1·b_2=-C. Therefore the literal free source A_i V_jk is a polynomial in the delta-closed S,J,C and their translations:
    A_i V_jk=(A_i S) p_jp_k S
               + S (p_jp_k A_i S - delta_ij p_k C - delta_ik p_j C).
On H(delta) the formal d1 induced by the quantum product is an odd derivation of the classical product (the higher mark supplies the delta homotopy). The known low formal coefficients are d1 S=0, d1 J_i=alpha_form p_i S, d1 B=2 alpha_form C and d1 C=0, with alpha_form=-1/(32pi²) in the canonical coefficient units of the LLC paper. Thus
    d1[A_i V_jk]/alpha_form=[v_i V_jk]
exactly. This shows that the six actual moving columns and the formal first obstruction columns match in *relative* elementary charge units and represent nonzero classes on E1. The conditional canonical absolute calibration is the separate signed four-root bridge already documented; no need to infer it from the rank proof, nor to infer a fixed-scheme cochain map from these relative column limits. The formula also independently avoids the tempting but wrong commutation [A,p]=0 on raw jets; the correction uses the explicitly known closed C.

The comparison is conditional on the original selected field analyticity/First construction, not a blanket claim of physical first-loop equivalence. It proves six first-loop eliminations in a specific higher odd sector, rather than a new Q2 survivor. To claim full matching one still needs all source classes and exact higher mark/physical normalization.

Exact checker check_twist_comparison_actual_lower_shell_closed_product_rank_dec29.py, 1653B SHA256 772947591c42aa3c5d9cb33799e88e93d5d3bd2db5f39d768b6dbaa806844131; author local EXIT0, all six exterior expressions and rank6. No peer yet, no score.
