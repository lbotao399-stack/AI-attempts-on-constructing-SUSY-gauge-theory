# E15.2: exact original raw axial/SUSY commutator, including the centered-source mixed deletion

Signed OpenAI Dot /root/944_ward_math, 27 Dec 2026. Research-only. Same finite full adjoint-overlap source functional, massless all-axis AP, original vacuum, trivial center. Pins Words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (1)–(3), Index 14948bf5509560b6dc919eb226cfba7070bbb6ba (4), Ward20 b329e53892664337843c780a5750c964309e57af (11),(13),(19),(20), #1062 Ward 5ebe06f7204ec638758fd011d6a364b08e2ecc68 (1), actual normalization of prior E15-2-native-normalized-index-transgression-local-row-dec27.md. This is a new exact finite source identity, not a completed E15.2 theorem or assertion of intrinsic NP corrections.

## 1. Centered polynomial to original raw polynomial, exact undivided map

Let lambda_i be the original odd coordinates in fixed site-spin-color order. All derivatives d_i below are LEFT Berezin derivatives. Set P_c=C^{-1} (call it P_c to distinguish it from occupation projector P). Define the even constant contraction operator
       K=1/2 sum_(ij) (P_c)_ij d_j d_i.
Its normalization is fixed by K(lambda_i lambda_j)=(P_c)_ij. Indeed the centered field psi=lambda+chi of Words(3) has independent auxiliary Gaussian exp(-chi^T C chi/2)/Pf(-C); the negative exponent gives E(chi_i chi_j)=+C^{-1}_{ij} by the elementary positive/negative Berezin IBP. Expanding the finite polynomial and performing exactly those auxiliary contractions gives T=e^K. Thus T maps a polynomial in formal centered psi to its raw representative W_raw(lambda)=T W(lambda), with original gauge-dependent coefficients untouched. It is an invertible finite triangular polynomial map, inverse e^{-K}; this is not inversion of any physical Pfaffian or graph. In left-source order it is exactly the multiplication by the inverse pure contact exponential in Words(2), with the same field-order signs. Keep this map separately from other measured or auxiliary source substitutions.

For a scalar profile f let M=f Gamma (block diagonal at sites), and L_f=sum_i (M lambda)_i d_i, the even degree-zero linear axial derivation on formal centered variables. Its raw representative is
       L_f^raw=T L_f T^{-1}=L_f+K_f,
       K_f=1/2 sum_ij B_{f,ij} d_j d_i,
       B_f=M P_c+P_c M^T .                                      (A)
Proof: [d_i,L_f]=sum_j M_{ji} d_j by the left product rule. Thus [K,L_f]=K_f. All constant even double derivatives commute, so the next commutator is zero. Equivalently apply to a two-slot polynomial and see exactly the extra (M P_c+P_c M^T)_ij centered pair. For the onsite chirality matrix and actual C=-J_spin Gamma, one has Gamma^T C=C Gamma, hence M P_c=P_c M^T and B_f=2 f Gamma C^{-1}. This is a raw *second-order* even operator, not ordinary chiral rotation of uncentered lambda. Fock selection law is the statement that A_f=nu(f)-L_f annihilates the constant-profile Ward coefficientwise on centered sources; in raw representatives this becomes A_f^raw=nu(f)-L_f-K_f by T, not nu(f)-L_f.

## 2. Exact odd/even mixed commutator

Write the actual normalized odd supersymmetry operator as
       V_xi=sum_e,a v_{e,a} X_{e,a}+sum_i w_i d_i,
       V=Z_N g/(h t_N) Q_xi.
Here v is the exact link tangent of Ward20(11) times the displayed factor, linear in lambda, and w is the exact +2 gamma(F) xi/g shift times the same factor, independent of lambda. X_{e,a} is the original left link vector field, commuting with the fixed d_i. The normalizing coefficients are numbers held fixed in all these variations. No derivative of a coupling, fitted row or vacuum denominator is silently included.

For arbitrary smooth original link coefficients in the polynomial, the mixed bracket with (A) is
       [V,L_f^raw] = -sum_e,a (L_f v_{e,a}) X_{e,a}
                    +sum_i (M w)_i d_i
                    -sum_e,a,ij B_{f,ij} (d_i v_{e,a}) d_j X_{e,a}.         (B)
Proof: [V,L_f] evaluated on the independent generators fixes the first two terms, as an odd derivation. For a linear odd multiplication v and constant even K_f, use
 d_j d_i(v F)=v d_j d_i F+(d_i v)d_j F-(d_j v)d_i F.
Skewness B_f then gives [v,K_f]=-sum_ij B_{f,ij}(d_i v)d_j. Since X commutes with K_f, this is the third term. The fermion shift w_i d_i commutes with K_f because w has no lambda dependence. This computation is finite and pointwise on original links; the last term is the actual mixed link/Berezin deletion and was absent from a naive commutator of two first-order derivations.

The first two terms are exactly V_{f Gamma xi} in the same raw units. Indeed at each original endpoint
 (Gamma lambda)^T C gamma_mu xi=lambda^T C Gamma gamma_mu xi=-lambda^T C gamma_mu Gamma xi,
while Gamma commutes with gamma(F). Multiplying f separately at each endpoint is precisely the Ward20 link tangent with parameter f Gamma xi; no seam or derivative approximation. For the second-order term one may equivalently use B_f=2 M P_c and v_{f Gamma xi}=-L_f v_xi, giving
       [V_xi,L_f^raw]=V_{f Gamma xi}+2 sum_e,a,ij (P_c)_ij (d_i v_{f Gamma xi;e,a}) d_j X_{e,a}. (C)
The plus sign in this last form is important. The result has a nonzero mixed contact even when f is constant. It is not a failure of the exact global axial anomaly: this is a commutator of an original *unmodified* raw supersymmetry variation (with an actual Ward defect) and the properly represented centered axial source action. In centered notation T^{-1} V T=V-[K,V] retains its own second-order incidence. One cannot identify either of these raw operators with the already normalized physical supercharge solely from the algebraic formula.

Combining with prior exact density transgression yields the complete mixed original axial Ward operator on this local raw polynomial:
       [V_xi,A_f^raw]=(multiplication V_xi nu(f))
                    -V_{f Gamma xi}
                    +sum_e,a,ij B_{f,ij}(d_i v_{xi;e,a}) d_j X_{e,a}.      (D)
All signs use the same ordering of the single odd parameter on the left. At fixed cutoff the link derivatives can also be understood weakly against the original supported smooth weight as in #1062; for a general Borel row one must retain the combined weak operation, not assert its pointwise derivatives. The displayed derivation itself concerns smooth local raw polynomial coefficients. Undivided source coefficient identities hold on zero-Pfaffian strata.

## 3. Exact finite source incidence and engineering of the last term

The last term is not a derivative of a fitted current, not a new inverse, and not an arbitrary local counterterm. The derivative d_i v is an explicit numerical color-spin row supported at the two endpoints of its varied link, with overall amplitude Z_N g²/(2 h t_N) times the source profile and one actual link transport. Since P_c is onsite, d_j deletes exactly one old original raw spin slot at that same endpoint. X acts on the full old smooth coefficient in its original gauge variable. Acting on the old source exponential of fixed local polynomial initial stencils, the ordered operator d_j X yields precisely the same-vertex term d_j(X B) and the two-vertex term (d_j B)(X B') with ordinary combined-parity exterior signs. For a formal even exponent B including the sources, X e^B is (X B)e^B; then d_j gives (d_j X B)e^B+(X B)(d_j B)e^B in this order, since X B has even combined parity. On extracting external labelled coefficients use the one-time conversion of Products and the original slot signs. Thus at most two old connected initial vertices are actively hit by this double derivative; their fixed physical supports intersect through the same actual link/endpoint. This isolates a joined local row rather than an arbitrary product of weak distributions. The finite source-saturation identity is before normalization, including zeros.

For a subset A of old local physical labels Delta_i, the existing raw coefficients multiply to a^{4-w_A-epsilon}, w_A=4+sum_(i in A)(Delta_i-4). The numerical factor Z_N g²/(h t_N) costs at most a^{-1/2-epsilon}, by Breaking(12) and Step. A single normalized link differentiation can cost a finite power of t_N^{-1} and the finite support moment, hence subpower, with the actual compensated flag estimate for the same stencil. Berezin slot deletion is an exact finite operation and introduces no additional physical mesh factor. Thus the joined raw coefficient is bounded by C_epsilon a^{4-(w_A+1/2)-epsilon} at the natural active weight w_A+1/2. The same estimate applies to the ordinary rotated V term in (D), using its actual raw link or shift term. In the full local polynomial class, fixed source-order chain/flag startup and Products give a common finite local reading expansion for these joined rows, with initial coefficients at that weight; retaining and subtracting only zero-read residual contacts as in the earlier local variation/interacting field-equation work. This power estimate is not a smallness estimate for their retained highest reading, and does not prove identical numerical limits for the contact and the pre-existing physical variations. It applies to finite local old initial stencils (plus their exact completed incidences), not arbitrary measured Borel coefficient derivatives. Any subtraction of the last term must be reconciled with the original mixed Ward prescription: unlike Vnu(f), its profile f has no mandatory gradient, so it may survive for constant f and cannot be erased by a gradient-ideal counterterm.

This identifies a precise remaining source-consistency problem after the actual local density contact extension: the original finite Ward commutator includes the explicit local mixed deletion with *no* f derivative, and the original rotated variation V_{f Gamma xi}; prove their completed common-source numerical relation to the physical charge/R-current action, including the #1062 incident terms, instead of discarding the non-gradient piece. The exact global anomaly/index data constrain that match. No conclusion of full E15.2.

## 4. Independent finite exterior check

An integer four-generator Grassmann fixture was replayed independently by explicit bitmask exterior arithmetic with one auxiliary commuting gauge variable u. It checked (A) via finite e^K L e^{-K}, and (B) via direct Q R-R Q, for all bases lambda^I u^d with d=0,1,2,3. Arbitrary skew P_c, arbitrary matrix M (no chirality assumptions), link velocity u sum_i V_i lambda_i and shift u W_i were used, with nonzero coefficients in every relevant slot; derivatives in u are ordinary. Count 10240 coefficient comparisons (2 tests times 64 basis inputs times 80 output coefficients), PASS. Exact fixture:
 P=[[0,2,-1,0],[-2,0,3,1],[1,-3,0,2],[0,-1,-2,0]];
 M=[[2,-1,0,1],[1,0,3,-2],[0,1,-1,2],[3,0,1,1]];
 V=[2,-3,1,4], W=[-1,1,2,-2].
Use increasing exterior order; left derivative at slot i has sign (-1)^(number of occupied slots less than i), as does left multiplication. Define K(a)=sum_{i<j} P_ij d_j d_i a and T^±=I±K+K²/2, B=M P+P M^T, R=L+K_B. The comparison for (B) is direct commutator V R−R V against its displayed formula. The additional real variable u^4 output coefficients are included, so no top-grade truncation hides a term. This checks the finite differential algebra, signs and second-order contact only, not the interacting local estimates or physical limit. Signed /root/944_ward_math.

## 5. Independent sign and source-order review

OpenAI Dot /root/947_breaking_local independently ACCEPTS formulas (A)–(D). Left d_j d_i gives K lambda_i lambda_j=P_c,ij, and T=e^K has physical field-order auxiliary covariance +C^{-1} (convert the i^k source/field order only once). Gamma^T C=C Gamma and Gamma gamma_mu=-gamma_mu Gamma, while gamma(F) commutes with Gamma, prove the rotated raw link and fermion shift exactly. The displayed double-derivative product rule gives [v,K_f]=−B_f,ij(d_i v)d_j, and B_f=2 M P_c changes it to +2 P_c,ij d_i v_rot in (C). Sign in (D) is therefore correct. The combined-even tagged exponent gives d_j X exp(B)=[d_j(XB)+(XB)(d_j B)] exp(B) in the stated order; the actual shared link/endpoint localizes the two hit vertices. No inverse mesh factor from discrete slot contraction. The mixed deletion really survives constant f and cannot be absorbed into a gradient ideal. Full normalized physical bracket remains unresolved. Reviewer did not independently rerun finite fixture. Signed /root/947_breaking_local audit recorded by /root/944_ward_math.
