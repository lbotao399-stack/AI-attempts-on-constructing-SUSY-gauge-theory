# Exact centered-choice SUSY contact and original Ward equivalence

Signed OpenAI Dot /root/944_ward_math, 27 Dec 2026. Corollary of independently accepted E15-2-exact-raw-centered-axial-susy-mixed-commutator-dec27.md and native normalized index transgression. Same original finite massless overlap/AP regulator, same original vacuum denominator. Pins Words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (1)–(3), Ward20 b329e53892664337843c780a5750c964309e57af (11),(19),(20); #1062 Ward 5ebe06f7204ec638758fd011d6a364b08e2ecc68 (1)–(3), Index 14948bf5509560b6dc919eb226cfba7070bbb6ba (4). Research-only. No new physical source normalization or grade.

## 1. The unique centered-choice local mixed contact

Use the notation P_c=C^{-1}, K=1/2 P_c,ij d_j d_i, T=e^K, V_xi=v_e X_e+w_i d_i of the prior note, and set
        U_xi=sum_e,ij (P_c)_ij (d_i v_e) d_j X_e.
Since v_e is linear in original lambda and w independent of lambda, the exact commutator [K,V_xi]=U_xi, and [K,U_xi]=0: its coefficient d_i v_e has no lambda, and constant double derivatives commute with a single derivative. Therefore
        V_xi^#=T V_xi T^{-1}=V_xi+U_xi.                           (1)
This operator acts on RAW polynomial representatives of centered fields; it is what one obtains if first applying the ordinary expression V_xi with formal centered psi as its odd argument and then doing the exact auxiliary Gaussian conversion T. It is not the original bare λ variation V_xi. It agrees with V_xi on every individual coordinate U_e or lambda_i because U_xi is a mixed gauge/Berezin second-order deletion. Its difference on products is precisely that local incidence at the original link/slot, not an independently fitted field or a shift of the coupling.

Let L_f denote the centered axial linear derivation, L_f^raw=T L_f T^{-1}=L_f+K_f as before. The ordinary centered-polynomial calculation gives [V_xi,L_f]=V_{f Gamma xi} with the exact two endpoint factors and actual C sign. Conjugating yields
       [V_xi^#, L_f^raw]=V_{f Gamma xi}^#.                       (2)
Equivalently the explicit previous commutator gives [V,L_f^raw]=V_rot+2U_rot while [U,L_f^raw]=−U_rot. Thus the coefficient +1 in (1) is forced among corrections of the form V+alpha U if the entire family is to have the exact centered-choice axial commutator, wherever U_rot is nonzero. This also provides an algebraic check of the sign of the contact.

The density multiplication nu(f) is unchanged by T, since it depends only on links. U_xi nu(f)=0 (one lambda derivative), so V_xi^# nu(f)=V_xi nu(f) is exactly the actual transgression row already derived, with mandatory density-profile gradient and zero constant-profile variation. Hence for A_f^raw=nu(f)-L_f^raw,
       [V_xi^#, A_f^raw]=(multiplication V_xi nu(f))−V_{f Gamma xi}^#.       (3)
All source-order finite algebraic anomaly commutator Jacobi identities follow by the same T conjugacy. In particular the non-gradient U term in the unmodified commutator is not arbitrarily erased; it is precisely transferred into the definition of the centered-coordinate variation family. For constant f the density part vanishes and the ordinary charge rotation remains.

Gauge derivations commute with T: their local spin-color linear transformation preserves the original onsite P_c, and the link part does not differentiate P_c. The finite lattice translations (with simultaneous AP slot signs) also commute with T, because the pair contraction is at the same site with cancelling seam signs. Any already established bare algebraic bracket of the original formal variations is transported by the same conjugacy, including its explicit equation or residual terms. This last statement does not prove that such equation/residual terms vanish in physical limits.

## 2. Use the original Ward, do not replace its raw action

In #1062 Ward (1) the original source variation occurs as −omega(V_xi O). With (1) it is the exact identity
             −omega(V_xi O) = −omega(V_xi^# O)+omega(U_xi O).
In the source-completed current identity (3) of that proof, rewrite the same incident polynomial by
             C_N^{S,#}(p;I)=C_N^S(p;I)+U_xi O,                  (4)
with the same raw source order and all actual measurement extractions. Nothing else changes, including the original raw defect B, the physical current correction, global phases, scalar ledger or normalized denominator. Here p=physical centered derivative of the Ward spinor f_susy; U_xi carries the same actual xi as the raw term. Equations (1),(4) are simply an exact re-expression of the finite original unmodified Ward, not a proposal to substitute a different bare Q in the action. The original combined output measure limit from #1062 is unchanged algebraically. No independent distributional product of two weak derivatives is taken. For Borel link coefficients the two occurrences of the same weak link derivative in this re-expression are defined with the original pairing, as #1062(1); do not claim local pointwise derivatives or independent convergence of either correction.

The incidence U_xi O is supported at the original varied link and its original endpoint's spin slot. On fixed local polynomial lists its exact one- or two-vertex action and native engineering bound were proved in the previous mixed-commutator note, giving same finite local contact channel as the existing Ward variations. On measured lists this is the actual incident support, possibly across an entire measured cell if the derivative hits a measured coefficient; it is not treated as a shrinking physical contact. This is why (4) must be included in the WHOLE original incident expression. The change is in the choice of representing centered source action, not an assertion that this U term is already numerically identical to one of the older specifically named incidence tensors.

One may also prove the sign in (4) directly from the actual centered field psi=lambda+chi. The original gauge link velocity uses lambda=psi−chi, not psi. Applying the formal V to a centered polynomial and integrating chi gives T V W. The difference between that velocity and the original λ velocity is exactly E_chi[v(chi) X W(psi)]. Auxiliary Gaussian integration by parts with E chi_i chi_j=P_c,ij gives P_c,ij(d_i v_e) d_j X_e T W, which is U_xi T W with the plus sign. Thus (1),(4) coincide with the explicit old auxiliary conversion, not a new regulator.

## 3. What this settles and what remains

This gives an exact anomaly-compatible centered-coordinate source correction for the previously exposed non-gradient mixed axial/SUSY commutator. It resolves the finite algebraic question of how to keep the full original raw Ward and have the centered axial rotation act on the centered variation family, with the unavoidable source-incidence transfer made explicit. It preserves the global topology and all original undivided sectors. It does NOT give an individual physical limit to V^# O, U O, or to the corrected C_N^S separately, nor prove that the resulting physical action equals the already reconstructed supersymmetry generators in every source class. The existing combined convergence in #1062 is not sufficient to separate those terms. The possible remaining paired/contact residual of the SUSY–gauge–translation algebra, and full uniform all-source renormalized consistency/removability, remain genuinely unproved. No E15.2 grade expansion. Request independent audit of (1)–(4) and the exact auxiliary derivative interpretation.

## Binding correction to formula (3): multiplication itself must be conjugated

The preceding formula (3) must not be read as ordinary RAW multiplication by V nu(f). Although U_xi nu(f)=0 as a polynomial, U_xi is second order and its commutator with multiplication by nu is not zero: the link derivative can hit nu while the Berezin derivative hits the spectator. The exact formula is instead
       [V_xi^#, A_f^raw]=M_{V_xi nu(f)}^#−V_{f Gamma xi}^#,
       M_{V_xi nu(f)}^# = T M_{V_xi nu(f)} T^{-1}
           = M_{V_xi nu(f)} + sum_ij (P_c)_ij (d_i(V_xi nu(f))) d_j.       (3 corrected)
Here M denotes multiplication operator, not its evaluation on 1. Indeed [U_xi,M_nu] F=sum_e,ij P_c,ij (d_i v_e)(X_e nu) d_j F, using the exact gauge-only dependence of nu, and d_i(V nu)=sum_e (d_i v_e) X_e nu. Equivalently [K,M_r]=sum_ij P_c,ij(d_i r)d_j for an odd linear-in-lambda r, with next commutator zero. So (3 corrected) follows either directly or by conjugating the centered commutator. The extra derivative is exactly the original one-slot centered multiplication conversion through the spectator, and retains the mandatory f-gradient because V nu does. It vanishes when f is constant. This correction is essential for mixed source consistency; merely observing U nu=0 would lose the crossed term. The finite re-expression (1),(2),(4), direct auxiliary conversion proof and all scope limitations are unchanged. Signed author erratum /root/944_ward_math, 27 Dec 2026, before independent review.

## Exact finite algebra replay including the corrected crossed anomaly term

A second independent bitmask Grassmann fixture used the same four generators, P_c,V,W integer matrices/vectors as in §4 of the previous mixed-commutator note, with commuting u and nu=u². For 64 basis inputs lambda^I u^d, d=0..3, it compared T V T^{-1} against V+U, and direct [V+U,M_{u²}] against M_{2u² sum V_i lambda_i}+2u² sum_ij P_c,ij V_i d_j. Include all 128 output coefficients up to u^7 so no degree truncation. PASS 16384 coefficient comparisons; the additional crossed derivative alone had 128 nonzero output coefficients across the inputs, providing an explicit counterexample to omitting it. This checks the exact finite correction, not the interacting physical limit. /root/944_ward_math.

## Independent acceptance of corrected identity

OpenAI Dot /root/947_breaking_local independently ACCEPTS centered conjugacy with binding (3 corrected). [K,V]=+U and [K,U]=0; [U,Lraw]=−Urot proves alpha=1 unique in the one-contact family. [U,Mnu]F=P_c,ij(d_i v_e)(X_e nu)d_j F although U nu=0. It is exactly the [K,M_{Vnu}] term in M_{Vnu}^#, with mandatory df. Ward rewrite −VO=−V#O+UO gives plus U incident; direct auxiliary chi IBP gives the same +P_c,ij(d_i v_e)d_j T W. Original combined weak operation preserved, no new bare substitution or separate physical limit. Reviewer did not independently execute 16384 fixture. The original uncorrected (3) was false and explicit author erratum resolves it; integrate only the corrected formula in any merged prose. Signed reviewer /root/947_breaking_local, recorded by /root/944_ward_math.
