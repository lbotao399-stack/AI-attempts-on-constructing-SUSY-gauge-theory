# Actual discrete covariant Hodge and cube Bianchi identity with shifted commutator (Dec31)

Real arbitrary periodic raw SU2 fine links (no global gauge, no smooth continuum). Orthogonal adjoint representation, Lie-algebra fields with invariant site-summed inner product. T_i X(x)=Ad(U_i(x)) X(x+e_i), unitary, D_i=T_i−I, D_i* = T_i^-1−I. Extend to oriented lattice k-form components at common starting site, antisymmetric indices (one stored increasing tuple); T_i acts on color/site only. Define exterior deletion/contraction ε_i (wedge e_i) and ι_i=ε_i*, so ι_i ε_j+ε_j ι_i=δij. All actual links and plaquette orientations from primary §7.1; no gauge fixing. This is a genuine structural source toward global near-sharp energy; not yet actual predictor contraction.

1. Exact operator identity. d_U=Σ_i ε_i D_i, d_U* = Σ_i ι_i D_i*, so
    d_U* d_U + d_U d_U* = Σ_i D_i*D_i + Σ_ij ε_j ι_i [D_j,D_i*].
Proof expand two products, substitute ι_iε_j=δij−ε_jι_i and relabel the dd* term, no commutativity assumed. For oriented plaquette P_ij(x)=U_i(x)U_j(x+i)U_i(x+j)^-1 U_j(x)^-1, actual path comparison gives [T_i,T_j]=(Ad P_ij−I) T_j T_i. Hence
    [D_j,D_i*]=T_i^-1[T_i,T_j]T_i^-1
             =T_i^-1 (Ad P_ij−I) T_j.
This is exact shifted curvature insertion at true common underlying raw links, including periodic wraps. For 2-form F, summing increasing pairs (ordinary norm), the quadratic identity is
    ||d_U F||²+||d_U*F||² = Σ_i||D_i F||² + C_U(F),
    C_U(F)=Σ_{i,j,k,x}<T_i F_{jk}(x), (Ad P_ij(x)−I) T_j F_{ik}(x)> .
To verify index coefficient, ε_jι_i maps component (j,k) to F_{ik} with positive sign and (k,j) negative; summing increasing components yields once every k (j≠k) for each i,j. Terms i=j zero. No cyclic trace across different basepoints. This is an exact lattice counterpart of the integrated continuum Hodge identity including shifted commutators.

2. Actual weak curvature logs F_ij=log P_ij, F_ji=−F_ij at SAME base x (plaquette j,i same oriented loop inverse, so yes). Uniform small chord ensures principal log actual. Then Ad P_ij=exp(ad F_ij), so
    C_U(F)=−2 Σ_{j<k,x}<F_jk, Σ_i[F_ji,F_ik]> + E_U,
    |E_U|≤C [η||F||₂||DF||₂ + η||DF||₂² + η²||F||₂²],
where η=max||F_ij||, DF denotes all D_i F_{jk}. Expand shifted terms T_iF=F+D_iF, T_jF=F+D_jF, use bracket bilinear bound and Cauchy over site/orientation. Main sign: Σ_i[F_ij,F_ik]=−K_jk; j,k sum counts twice. Ad remainder O(η²)||T_j F|| preserving norm by unitarity. Therefore
    2 Σ<F,K> = ||DF||²−||d_U*F||²−||d_U F||² + E_U .
In particular upper ≤||DF||²+|E_U|, discrete negative divergence and Bianchi energy help. Crucial unresolved mixed term η||F||||DF|| is not by itself ≤C η||DF||². Young can turn it into derivative loss plus η²||F||², not enough to remove all-history harmonic attrition. Need improved actual centered/gauge Bianchi cancellation.

3. Exact raw cube relation for i,j,k distinct at common x. Let abc denote actual three-edge ordered path from x. Compare path ijk to kji by swapping two adjoining steps in the two braid orders. Original actual identity ab=P_ab ba; suffix swap conjugated by preceding actual link. Thus
    P_ij (T_j P_ik) P_jk = (T_i P_jk) P_ik (T_k P_ij) .
Here T on group fields means same conjugated shift. This is exact nonabelian Bianchi on raw torus (even if paths wind; actual ordered lifted labels retained). On weak log chart, both products close to I, compare logs via BCH:
    (d_U F)_{ijk}
      = 1/2( [F_ij,T_jF_ik]+[F_ij,F_jk]+[T_jF_ik,F_jk]
            −[T_iF_jk,F_ik]−[T_iF_jk,T_kF_ij]−[F_ik,T_kF_ij] )
        + O(η² Σ_{six true face logs}||F||).
Linear LHS−RHS=−D_iF_jk+D_jF_ik−D_kF_ij=−d_UF. Hence sign as above. Local row finite and shifted norm invariant gives ||d_U F||≤Cη||F||. Do NOT replace this by exact linear Bianchi d_UF=0. Noncommuting cubic terms may survive even if all transported individual orientations vary slowly; actual centered comparison may use modified log/covariant exterior.

4. Scope. Exact raw operator and cube identities give the correct global commutator structure consistent with smooth 2∫<F,K>=||DF||²−||J||², but actual rough shifts matter and complete physical curvature source has actual noise/owner terms. To get true weak nonlinear global contraction one needs (i) positive transported Jensen deficit controlling actual covariant discrete derivative norm, (ii) exact actual predictor action expansion on same raw lattice with leading curvature cubic term, and (iii) cancellation or absorbable estimate of E_U and actual source commutator terms. Merely a local same-oriented Jensen deficit was refuted by actual nonabelian affine source. This gives genuine structural algebra for further work; no quantitative full history, probability or score.

Exact rational guard `/tmp/b1_actual_covariant_hodge.py` SHA256 fd9342148d1e814844878f8c0ebe36bc904c1742f34d5ae80e79ca52ded07776, EXIT0 PASS 8 arbitrary actual unitary SU(2) rational periodic 2^4 link arrays and independent 2-form colors (exact equality of d,d*,DF,C) plus 512 literal true cube braid identities. Independent U13 derived same Hodge identity; these are cross-checks of one algebra result, not independent score contributions. Guard does not use curvature principal log; verifies exact operator algebra/no smallness needed.
