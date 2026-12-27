# Exact centered projected finite extraction for the antisymmetric QG×R marginal

Signed /root/944_ward_math. Original source algebra, research only. Companion exact raw adjoint E15-2-active-overlap-raw-axial-adjoint-eliminates-defect-dec27.md and marginal obstruction E15-2-same-charge-trace-current-marginal-contact-extraction-obstruction-dec27.md. Work at the literal finite massless all-axis AP adjoint cutoff, trivial center, same original weighted positive Berezin functional. No fit, inversion of physical spin matrix, or new source counterterm. Exact Ward20 (11),(14)–(20), #1062 Ward(1)–(3), Index(4), Words(5), Products(4)–(9).

## 1. Operators and centering: project EACH factor, not only the total charge
Let raw D_alpha=M_{B_alpha}−V_alpha, raw H_alpha=[D_alpha,A_f]+D_{fΓξ_alpha}; raw G_alpha=L_fj_alpha+j_rot,α−V_alpha R_f and C_alpha=Π_{f,ij}(d_i j_alpha)d_j as in exact adjoint (3). For commuting test spinors ξ_α in the same native chirality τ, raw expectation identity is E_raw(H_alpha O)=E_raw((M_{G_alpha}+C_alpha) O). Raw Ward E_raw(D_alpha O)=E_raw(M_{j_alpha}O).

Use fixed P=C^-1, T=exp(½P_{ij} d_j d_i) on the finite polynomial ring; E_c(O)=E_raw(T O). Conjugate all operators by T^-1 O T (write tilde). Since [K_0,L_f]=K_f and all constant pair derivatives commute, the exact centered axial operator is
  Atilde_f = M_ν − L_f.
Also T^-1 M_{λ_i} T= c_i := M_{λ_i}−P_ij d_j, and {c_i,c_j}=0 (P skew). Here λ in T-conjugated algebra is the centered slot variable, not a statement about a free physical field.

The centered functional is exactly Z4 invariant by original index and saturation. Let σ(O)=- denote the component changing centered charge by −τ mod4, σ=+ the component +τ. Denote
 D_α^-=(Dtilde_α)^-, H_α^-=(Htilde_α)^-, Γ_α^-=(T^-1 M_{G_α}T)^-, J_α^-=(T^-1 M_{j_α}T)^-=M_{j_α}.
The last identity holds since literal j is linear in the −τ Weyl slot, while its one contraction P d has the opposite centered charge. Atilde neutral, so H_α^-=[D_α^-,Atilde]+D_rot,α^- exactly. The Cα term is already of definite charge +τ and T commutes with its derivatives/gauge numerical coefficients; its − projection is identically zero as operator. It follows for ALL centered tested polynomials (both charges, by decomposition) from original finite Ward:
  E_c(D_α^- O)=E_c(J_α^- O),  E_c(H_α^- O)=E_c(Γ_α^- O).            (A)
This is functional equality, NOT equality of the operators. The multiplication Γ_α^- includes derivatives; it is not simply multiplication by the projected centered singleton.

For the desired antisymmetric two-q contact with R, O is the COMPLETE original centered R neutral vector and W of charge 2τ mod4, and the two operations each lower charge by τ. Inserting H into D must project EACH factor separately. If one projects only total charge2, the opposite-charge +,+ term has the SAME total charge and is not killed by Z4. Thus the earlier single-H crossed-deletion simplification cannot be applied blindly inside a second same-chirality Ward.

## 2. Exact nested expectation extraction
All D,H,J,Γ hereafter minus components and odd. Use (A) on complete ordered products, not factorized expectations. With {.,.} the graded bracket of the odd operations:
  E_c({D_β,H_α} O)
    = E_c(J_β H_α O + Γ_α D_β O)
    = E_c(( {J_β,H_α} + {D_β,Γ_α} − {J_β,Γ_α} ) O).              (B)
Proof: move Jβ past Hα with its exact anticommutator, use (A), then move Γα past Dβ with its exact anticommutator, use (A), and combine −ΓαJβ−JβΓα. No Berezin inversion or further derivatives of weak Borel coefficients used; first prove for smooth polynomial physical source labels, then only use actual permitted weak pairing separately.

The first term in (B) is explicitly an ordinary current-pair contact plus axial action:
  {J_β,H_α}
   = -{D_α,M_{L_f j_β}} - [Atilde,{D_α,J_β}] + {D_rot,α,J_β}.      (C)
Indeed [Atilde,Jβ]=−M_{Ljβ}, since ν multiplication commutes and L derivation; graded Jacobi
  {J,[D,A]}={D,[A,J]}−[A,{D,J}].
All terms {Dα,Jβ} are exact original two-current source operator contacts, not assumed separated. In particular the axial action of that operator retains differentiation of every density/contact coefficient. Eq(C) explains precisely where the original E13 current-incident prescription enters this computation; it does not assert that E13 already supplies the extra nested local action on every G-derived row.

Combining (B),(C) solves for the original projected QG contact expectation:
  E_c({D_β,Γ_α}O)
   = E_c(({D_β,H_α}+{D_α,M_{Lj_β}}+[Atilde,{D_α,J_β}]
                    −{D_rot,α,J_β}+{J_β,Γ_α})O).                (D)
Take explicit antisymmetric test a,b and the charged mass reader P3 on the complete local R profile group, as in previous tensor obstruction. The antisymmetric {Dβ,Hα} combination is precisely the unprovided extra finite source datum; symmetric Jacobi controls only its alpha-beta symmetrization. The remaining terms in (D) are explicit known source shapes for a genuine evaluation, not independent physical fit parameters.

## 3. A direct raw variation shortcut and its indispensable opposite-charge correction
The exact unprojected raw algebra on smooth polynomials has {D_β,M_{G_α}}=−M_{V_β G_α}, because both odd multiplication operators anticommute and V is an odd derivation. Conjugate then project charge 2τ:
   {D_β^-,Γ_α^-}
      = −(T^-1 M_{V_β G_α}T)^{(2τ)}
        −{D_β^+,Γ_α^+}.                                       (E)
This is an exact finite shortcut to the single explicit raw derivative VβGα, plus a **necessary** same-total-charge opposite-sector correction. Every term on RHS has charge2 and can couple to the actual charged mass beside R. The second term must not be removed by the usual one-label selection. In particular Dβ^+=(T^-1 M_Bβ T)^+ + Uβ, where T^-1 Vβ T=Vβ−Uβ and Uβ=P_ij(d_i vβ,e)d_j X_e (charge +τ) exactly at fixed original smooth links. Thus the opposite term includes a genuine original defect/collar derivative contact; it is not automatically the vanishing singly projected E15 Cα row. A proof that this correction vanishes or agrees with the original incident terms requires actual source contraction algebra and native normalization.

For explicit evaluation, write any raw odd linear/cubic row F=l_i λ_i+(1/6)f_{ijk} λ_iλ_jλ_k with skew f. Then
  Γ_F = l_i c_i + (1/6) f_{ijk} c_i c_j c_k
      = (l_k−(1/2) f_{ijk} P_ij)c_k + (1/6)f_{ijk}:c_i c_j c_k:,
where colons mean ordinary graded normal ordering of centered multiplication and annihilation, omitting CAR contractions. This is exact finite algebra since c_i c_j=:c_i c_j:−P_ij, and the three triple contractions have the signs −P_ij c_k,+P_ik c_j,−P_jk c_i. Each switch of a slot from λ_i to −P_ij d_j changes its centered charge by 2 mod4; therefore a raw charge-q coefficient contributes to Γ_F^q at even derivative count and to Γ_F^{-q} at odd count, AFTER including internal contraction linear terms. This is an explicit finite formula for every ΓG and every linear/cubic B component, including wrong-charge raw terms. The defining anticommutator of Γ_B^+ and Γ_G^+ contains ONLY local CAR-connected terms (all no-contraction odd products cancel); derivative terms of Uβ hit the original true G chain or remaining source. This gives an exact finite enumerator of the opposite correction, but no estimate for its actual mass read yet. Existing Ward(1) and collar normalization apply to the total original connected weighted term, not a division by its smooth collar weight.

## 4. Scope
Equations (D),(E) give two genuinely finite extraction routes for the missing actual antisymmetric QG×R mass coefficient: nested original current-incident source evaluation or explicit local derivative and opposite-sector correction. They preserve the original charge projection and identify an additional contribution that is invisible in a naive raw VβGα calculation. No continuum scalar value, no E15 grade. Independent sign, normal-order and charge audit requested. 
Signed /root/944_ward_math.
Independent exact finite algebra ACCEPT. [K0,Mλ_i]=P_ij d_j and T^-1 λ T=c_i=λ_i−Pd, CAR normal contraction c_i c_j−:c_i c_j:=−P_ij; triple contractions −P_ij c_k,+P_ik c_j,−P_jk c_i yield exactly l_k−½f_ijk P_ij. (B) applies projected functional Ward on complete ordered products twice, giving −ΓαJβ−JβΓα. Graded Jacobi (C) sign {J,[D,A]}={D,[A,J]}−[A,{D,J}], [A,J]=−M_Lj. For (E) unprojected raw {D,M_G}=−M_{VG}, since B,G odd multipliers anticommute; total congruence2 includes BOTH (−,−) and (+,+), mixed charge0. Thus opposite-sector subtraction indispensable even with same-chirality external tests. T^-1 V T=V−P_ij(d_i v)d_j X_e so U appears with plus in conjugated D. No operator equality inferred from functional projected Ward, no separate weighted collar/defect cancellation in opposite-sector term. This identifies a real extra same-charge contact coefficient, not normalized physical limit. Signed /root/947_breaking_local.
## 5. Undivided Berezin adjoint removes the remaining opposite-sector defect exactly
This improves (E), which alone left a B/collar correction. Define the raw differential operator L_alpha=T Γ_α^- T^-1. It has odd parity, finite order≤3 in the raw Berezin derivatives, no gauge derivatives, and smooth local gauge coefficients. Let R_alpha^- be its actual undivided fixed-link adjoint multiplication representative, i.e.
   E_raw(L_alpha X)=E_raw(R_alpha^- X)
for every X. Its explicit polynomial is below. For the specified O charge2, E_c({D_β^-,Γ_α^-} O)=E_raw({D_β,L_α} T O) exactly: the opposite charge of D gives final charge2, forbidden. This step projects ΓG once and retains full D only INSIDE THIS projected pairing; it does not drop the +,+ correction of (E) without doing the work.

For any such odd L with odd adjoint R_L, the exact raw Ward and product rule give
 E_raw({D,L}X)=E_raw(j L X+R_L D X)
             =E_raw(j L X−j R_L X−(V R_L)X)
             =E_raw(({M_j,L}−M_{V R_L})X).                         (F)
In line 2 use D(R_L X)=−R_L D X−(V R_L)X, valid for the full original D=M_B−V. In the last line move j past L by the odd anticommutator and use adjoint R_L j=−j R_L. Thus the full ORIGINAL B/collar cancels again, now even for the properly double-charge-projected source. The derivation is undivided and uses only the exact weighted original Ward, once with the smooth R_L product. No derivative of B used.

### 5a. Explicit projected L and its adjoint
For centered charge rotation U_θ=exp(iθ L_Γ) on polynomials, conjugation by T U_θ T^-1 changes raw multiplication λ_i to
 e^{iθχ_i} λ_i+(e^{iθχ_i}−e^{-iθχ_i})P_ij d_j
for χ_i=±1. At θ=0,π this is scalar rotation of λ; at θ=π/2,3π/2 it is scalar rotation of b_i=λ_i+2P_ij d_j. Therefore for raw odd homogeneous F_q of charge q=±τ mod4, the component L_- derived from F_q is exactly
    L_-(F_q)= ½ ( M_{F_q(λ)} + s_q F_q(b)), s_q=+1 when q=−τ, −1 otherwise.       (G)
The b_i anticommute since P skew. This Z4 average is exact even for nonzero topology; no determinant or chirality expansion of D required.

Let A=CD, Y=(1−2D)λ, K_{ij}=−2[(1−2D)P]_{ij}, skew by DP=PD^T. Fixed U undivided left integration gives, for a polynomial F of parity p,
  E_raw(F b_i X)=E_raw([F Y_i+(-1)^{p+1}2P_ij d_j F] X).             (H)
Indeed differentiate the full positive density exp(½λ^TAλ)F X; d_j exp S=(Aλ)_j exp S and moving Aλ past F yields 2P A=2D with a minus sign. Thus adjoints of ordered b monomials are
  b_i ↦Y_i,
  b_i b_j ↦Y_iY_j+K_ij,
  b_i b_j b_k ↦Y_iY_jY_k+K_ijY_k−K_ikY_j+K_jkY_i.
For F_q=l_i^(q) λ_i+ f^(q)_ijk λ_iλ_jλ_k/6 (skew f), put
  B_q=l_i Y_i+(1/6)f_ijk Y_iY_jY_k+(1/2)f_ijk K_ijY_k.
Then the desired multiplication representative is
    R_α^-=½ Σ_q(F_q(λ)+s_q B_q).                                   (I)
The F_q are just the raw homogeneous pieces of the exact original G_α; all coefficients held in their original gauge/root/site order. This polynomial depends on D, not D^-1, and retains all originally internal CAR/physical local contractions.

### 5b. Explicit remaining incidence
For j_β=j_i λ_i linear, {M_j,b_i}=2P_ij j_j, hence the anticommutator with (G) is a lower-degree local differential coefficient, whose undivided adjoint is
   C_{βα}=Σ_q s_q [l_i^(q)(Pj_β)_i + ½ f^(q)_ijk(Pj_β)_i(Y_jY_k+K_jk)].          (J)
Derivation: move M_j across the three ordered b's with alternating sign; contraction with skew f gives three equal contributions, and the ½ of (G) cancels the factor2 from {M_j,b}. For the one-slot term the same factors cancel.

Thus the exact ORIGINAL properly projected contact source is now a single smooth even multiplication row:
  E_c({D_β^-,Γ_α^-} O)=E_raw(W_{βα} T O),
  W_{βα}=−V_β R_α^-+C_{βα}.                                        (K)
It has at most four spin slots, no B or collar derivative, true gapped local chain moments of D, X_eD, X_{e'}X_eD and fixed profiles. All original physical crossing contacts with R and W must still be kept when converting back to centered source; do not replace Y by λ or K by a constant at arbitrary fields. This is a new exact two-action finite simplification, not a numerical weak mixing result. It eliminates the apparent obstacle in (E) via a different exact operation rather than bounding the opposite sector separately.

### 5c. Independent exact finite replay by author
Using exterior algebra matrices on four generators (two slots each chirality), P two skew blocks, checked 109 exact integer operator comparisons: T inverse, conjugated c_i CAR, all 4³ bivariate/triple normal-order signs (including repeated indices), twelve independent odd linear/cubic row fixtures for shortcut (E) and graded Jacobi (C). Separately on seven arbitrary skew A=CD fixtures (including possible singular; no inverse used), density exp S exactly polynomial through degree4, compared 336 exact integer functional/operator identities: every b_i b_j adjoint, every distinct odd monomial projection (G), b_i and b_i b_j b_k adjoints, adjoint of resulting L_- (I), and contact {j,L_-} adjoint (J) for an actual single j. All PASS. This checks finite signs, including unequal raw charges; not a physical integral. 
Signed /root/944_ward_math.
Independent exact undivided §§5–5c ACCEPT. D(R_LX)=−R_L DX−(V R_L)X for odd R_L, and moving odd j across L introduces −R_L j=+j R_L, exactly cancels in (F), no B/collar derivative. Raw conjugated Z4 rotation formula gives b=λ+2Pd at odd quarter-turn and projection (G) signs. H integration by parts parity (-1)^{p+1} and K_ij=−2[(1−2D)P]_ij; ordered b²,b³ adjoints follow recursive H with actual skew pair. {λ_j,b_i}=2P_ij gives J factors, all true skew f signs retained. In specific centered O charge2, replacing D^- by full D *inside* projected ΓG^- anticommutator loses only D^+ΓG^- of charge0 times O2 (zero), never dropping +,+ from unprojected shortcut. Thus K exact smooth even multiplication representative on original weighted all-rank finite pairing. No physical mass contact evaluation inferred. Signed /root/947_breaking_local.
## 6. Exact compact hatted projection of the original cubic G piece
This further reduces the critical weak4 flat spin4/spin2 calculations without a triple-CAR enumerator at each gauge field. Use Y=1−2D, widehat Γ=ΓY, ar Y=ΓYΓ. GW gives YΓY=Γ, widehat Γ²=1. Put Q=Q_f=[D,f]ΓY and E_e=X_e D, Q_e=X_e Q. The complete raw G cubic is minus the sum of F_e where
   F_e(λ)=½ v_e(λ) λ^T C Q_e λ
and v_e is the actual linear link velocity row selecting raw chirality −τ (all scalar units, endpoints included). The original row v_e transforms v_e Γ=−τ v_e. The matrices C Q_e are skew.

The exact identities
   YΓ Q ΓY=−Q,
   J_e:=YΓ Q_e ΓY=−Q_e+2 B_e,
   B_e=E_e Γ[D,f]−[D,f]Γ E_e,                                    (L)
follow by commuting YΓY=Γ with f, then differentiating the first identity. In its derivative proof Γ Q ΓY=Γ[D,f] and YΓ QΓ=−[D,f]Γ exactly. Also
   Tr(Q ar Y)=Tr([D,f]Γ)=0,
   Tr(Q_e ar Y)=2 Tr(Q Γ E_e Γ).                               (M)

For a raw cubic monomial the sign s_q of projection (G) is τ χ_iχ_jχ_k (product of its three raw slot chiralities). Hence R_- of F_e is exactly half of F_e(λ) MINUS the adjoint of ½ v_e(b) b^T C Γ Q_e Γ b: the three Γ insertions supply s_q, and v_eΓ=−τ v_e. Apply the triple adjoint (H), contracting skew Q_e:
 adjoint[½ v(b)b^T B' b]
   =½ v(Yλ)(Yλ)^T B' Yλ + v K B' Yλ − ½ v(Yλ) Tr(B'K),
where B'=C Γ Q_e Γ. Here K=−2YP, so v K B' Yλ=−2 v J_e λ, and Tr(B'K)=−2 Tr(Q_e ar Y). Thus
  R_-(F_e)= ¼ v(λ) λ^T C Q_e λ
             −¼ v(Yλ) λ^T C J_e λ
             + v J_e λ − ½ v(Yλ) Tr(Q_e ar Y)
           = ½ v((1−D)λ) λ^TC Q_e λ
             −½ v(Yλ) λ^TC B_e λ
             + v(-Q_e+2B_e)λ
             − v(Yλ) Tr(Q Γ E_e Γ).                              (N)
The result for G uses MINUS this sum, with the original linear G term projected by its exact hatted projector. Distinguish v(λ) the odd Grassmann velocity from v J_e λ the linear row, not a cubic product. This is an exact original all-rank identity, one-slot contraction terms included. If using (N) do not separately add their internal K/CAR contributions from (I). It is particularly suited to the raw g⁴ flat spin2/4 part of −Vβ R_-: at flat F=0, Vβ spin shift vanishes, so these terms are exactly the gauge derivative of (N), with original endpoint derivative of v, and finite D1/D2 derivatives in Q_e,B_e, and trace. No inverse, no additional collar, no discarded derivative-on-Y term. Still requires actual critical spin contraction beside R and other weak4 gauge/open contributions. Request independent sign/Clifford audit.
Signed /root/944_ward_math.

Exact author replay of (L)–(N): rational four-spin paired occupied graph with c,s=(3/5,4/5),(5/13,12/13),(8/17,15/17), P=diag(J,−J), C=P^-1, Γ=diag(+,+,−,−), D=[[c²I,csI],[-csI,c²I]], tangent E=dD/dθ using c'=−s,s'=c. Two independent diagonal f commuting with Γ,P (algebra test, not physical lattice profile), two −chiral velocity rows. Direct matrix identities (L),(M), exact T/charge projection of cubic multiplication, then comparison of undivided positive-density functional on every 16 raw Grassmann basis monomial against (N). 204 exact rational comparisons PASS. Together with previous 445 checks this verifies exact finite sign/adjoint algebra, not a lattice coefficient integral.
Independent exact §6 compact projected cubic ACCEPT. For three slots q=Σχ mod4, s_q=τχ_iχ_jχ_k (check all four χ multiplicities), so vΓ=−τv gives the minus sign on hatted b³ adjoint. YΓY=Γ and [f,Γ]=0 imply [D,f] anticommutes with the hatted transfer in exactly (L); differentiated identities ΓQΓY=Γ[D,f], YΓQΓ=−[D,f]Γ yield +2(EΓ[D,f]−[D,f]ΓE). Cyclic Tr(Q barY)=Tr([D,f]Γ)=0 yields (M). The cubic adjoint contractions are v K B′ Yλ−½v(Yλ)Tr(B′K); first equals −2v J_e λ and latter trace −2Tr(Q_e barY), including original skew order. Multiplying by −½ projection and inserting J_e gives (N) with +v J_e λ and negative trace term. G carries the original overall minus. The formula retains all linear internal contractions, so do not re-add them in weak4. Only exact finite algebra, not stationary derivative/physical coefficient. Signed /root/947_breaking_local.