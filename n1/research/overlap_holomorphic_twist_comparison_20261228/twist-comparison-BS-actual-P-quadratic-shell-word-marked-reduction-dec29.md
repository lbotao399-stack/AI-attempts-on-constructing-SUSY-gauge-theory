# Operation-defined BS scalar P source from 18 finite First shell words; its physical charge reduces to low Z marks (Dec29)

This extends the actual moving-source idea to the important N=6 scalar survivor BS. It does not determine the original literal fixed P source scheme or its numerical physical next coefficient. It constructs an explicit, non-fitted physical P source with the same free limit and reduces its charge to a finite roster of actual separated low-density operations. Original selected First/Product/Ring hypotheses, same phase/normalization and three separately assigned matrices throughout. Pinned First 7e2782608c928f42c08c2967ecef9a8501b63f94, Product c149eb433c5be3426445a436f9a94a9a0183cce2, Ring 4629843c811d36c8e112872260f01e1b62331204 Lemma4, #1103 Scale a8e936ba958e9a57c6089f5ed8b5c42708b9c89d. The exact relative P and delta P=SC are from the existing corrected N6 scalar survivor source.

## 1. A concrete quadratic-shell realization of the free P

The usual notation x,y,u,z,v for c_1,c_2,c_11,c_12,c_22, epsilon(X,Y,Z) with ordered odd color signs as before. A pure-odd alternating triple is symmetric in its jet labels because the Grassmann and color-exchange signs cancel. Let V0,V1 be spin1 highest-weight pure-odd triples at N=6, r=3:
  V0=epsilon(y,y,c_1111)-2epsilon(y,x,c_1112)+epsilon(x,x,c_1122),
  V1=epsilon(y,z,c_111)-epsilon(y,u,c_112)-epsilon(v,x,c_111)+epsilon(x,z,c_112).
Both are killed by the dotted raising operator; exact coefficients checked in the attached checker. Apply U_1=A_{z_1²}, the odd B shell of First (10), c_A→a(a-1)b_{A-2e1}. This lowers opposite weight by one and preserves N. Let Pi_0 be the genuine scalar spin projection, on this free image given by (1-FE/2)(1-FE/6) since the possible spins are 0,1,2. The exact color/Grassmann identities are
    Pi_0 U_1 V0=(20/3) PA,
    Pi_0 U_1 V1=-4 PB.
Therefore
    P=Pi_0 U_1[-V0/80+V1/24]
has the desired literal free value -PA/12-PB/6, with delta P=SC. This solves for the source using exact universal free shell operations BEFORE any numerical physical charge computation. It does not fit physical output numbers.

## 2. Explicit physical word construction, no high q source assumed

First §4.1 defines the odd quadratic B shells U_i,U_ij and odd linear Z shells V_i,V_ij (the notation V_i in First is an operator, not the preceding V0,V1 vectors). The even shell anticommutators L_i={U_i,V_i}, L_ij={U_ij,V_ij} have diagonal free eigenvalues (11). We use genuine actual normalized shell matrices in their definitions, with each kernel scalar fixed by its stated nonzero free normalization and the same factor for its first and second variations. They are bounded and converge, not assumed exactly diagonal physically. Define F_i=L_i+1000 L_ij for i≠j. On a pure odd triple of total N<=6 its free eigenvalue is sum_a [a_i(a_i-1)(2a_i-1)+1000 a_i² a_j]. The factor 1000 separates different possible increments (First (12)); all L_i increments in this range have absolute value <1000.

Every pure triple in the above V0,V1 has a fixed finite actual word built as follows. If all labels have derivative order one, start with the correct polarization of the exact moving seed X_w=c_w·[c_w,c_w], with its ordinary symmetric polarization convention. Otherwise choose a maximum-order label and the first available nonzero derivative index i, reverse that derivative, recursively build its predecessor triple, and apply the actual translation p_i. In the free algebra the result is the sum of raised-label triples, and the desired eigenvalue lambda of F_i is distinct from the other nonzero terms. Apply the interpolation polynomial prod_{mu!=lambda}(F_i-mu)/(lambda-mu), using the exact free eigenvalues of that finite derivative expansion, then divide by the multiplicity of the raised label in the predecessor. At finite l apply the SAME explicit word polynomial in actual F_i matrices; do not re-fit eigenvalues or pretend exact physical projection. Its limit is the desired pure triple by continuity. The exact standalone checker, using the earlier pinned exterior functions, verifies recursively all 18 distinct triple words through N=6 and the resulting P. All words preserve or increase N to at most 6. Use genuine normalized compact projections at the final V0,V1 to their spin1 highest components and Pi_0 on the final P source; limits unchanged. This defines a particular physical moving Pcal_l→P.

Crucially the only seed X is exactly T_l-closed. Other operations are translations, compact spin projections, and shells of the known exact low B and Z densities. Their charge actions are the actual gamma_l C and zeta_l X. Thus the charge of Pcal_l can be computed by the original separated identities, without an independent unknown high current acting on P.

## 3. Exact marked-operation charge recursion

For each B shell U and Z shell V with normalization as above, U^C and V^X denote the same shell with varied density C and X, respectively, including the same polynomial coefficient and the separately assigned varied input/output top. In the exact finite reduced source roster the original Ward gives
  {T_l,U_l}=-gamma_l U_l^C+O(M^{-1+5epsilon}),
  {T_l,V_l}=-zeta_l V_l^X+O(M^{-1+5epsilon}).
T is odd, U,V are odd; U^C,V^X even. Each formula is shorthand for the three separate fixed-top operators in First (5),(6). Consequently
  [T_l,L_l]=zeta_l(U_l V_l^X-V_l^X U_l)
             +gamma_l(V_l U_l^C-U_l^C V_l)+O(M^{-1+5epsilon})
for L={U,V}; the finite word products retain their original order. For a polynomial p(F), [T,p(F)] expands as the exact sum inserting [T,F] at each letter of each monomial. Translations and compact rotations commute with the physical selected charge; the seed X is exact closed. The boundedness of all matrices and the fixed finite word length propagate the original errors with one fixed constant, not one inverse-coupling factor per recursive layer.

Applying this recursion to the explicit Pcal word produces two finite bounded actual replacement rosters Zmark_l and Bmark_l, each completely specified by the word and the above commutators, with
    T_l Pcal_l=zeta_l Zmark_l+gamma_l Bmark_l+O(M^{-1+5epsilon}).
This is a concrete physical low-operation assay for Pcal, not a symbolic postulate of a higher-loop action. By First (3) and gamma=o(|zeta|), its leading limit is Zmark_l→-SC.

There is a further simplification at the first-positive physical order. In every pure-odd interpolation stage the free V shell acts only on b, so V annihilates the current pure-odd word. The B-varied quadratic shell U^C is a dotted rotation by Ring Lemma4(b), hence preserves pure-odd type; both V U^C and U^C V annihilate pure-odd free input. Thus all interior B-mark terms have zero free limit. The final B mark U_1^C acts as a rotation on the spin1 highest input, and the scalar projection annihilates it exactly at the free limit. Therefore Bmark_l→0 on this explicitly moving Pcal word, independently of the numerical scale of the relative shell phase (same normalization still required). The source test reduces to
    T_l Pcal_l=zeta_l Zmark_l+o(|gamma_l|).
This holds directly under First/Product lower gamma bound and ordinary operation convergence; no physical coupling-rate assumption needed. In canonical signed conditional units zeta_l~g_l, gamma_l~g_l², computing the first-positive correction to Zmark_l suffices to determine the actual qPcal coefficient at order g². It is a first-positive normalized response of the specific low-shell matrices (B,Z,X shells and their word composition), not the high qP grade2 current integral. The actual low marked operation first-positive rates, original Gram and receiver, and coupling comparison still must be supplied. We have not asserted Zmark_l+SC=O(g_l), nor that its coefficient vanishes, nor that Pcal is the literal fixed P through order g.

Likewise the BS physical correction based on the earlier exact scalar rank theorem can use this moving source, but matching the formal corrected BS with the original fixed local section requires the actual first-positive Pcal-to-P source map and the corresponding marked product map. No spectral d2 lift, numerical raw Q2 or full semi-chiral ring claim. This identifies a finite alternative route to the actual high source charge while retaining exact same-physical-operation normalization.

Checker check_twist_comparison_BS_actual_P_quadratic_shell_word_dec29.py, 2412B SHA256 c8fcd887da760b627977fc7935319b7b40ee813f6a5947d64842bfcfc1a19a1f, exact local EXIT0, requires the already archived exact 5590B exterior operation-defined source checker alongside it. 18 explicit triple-word checks, exact scalar projection coefficients and deltaP=SC verified. Peer pending.
