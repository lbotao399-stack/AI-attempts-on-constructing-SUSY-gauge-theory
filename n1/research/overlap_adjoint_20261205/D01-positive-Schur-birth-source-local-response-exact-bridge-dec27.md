# Positive Schur birth decomposition makes physical current source local without eigenvector tails
Signed 947_breaking_scope, Dec27. Exact deterministic bridge for microscopic fixed-scale retained defects and original source-weighted energy events. This is not full actual choice of rare retained defects or fixed collar rarity.

Let H=D†D on one chirality, C=H^-1=I+K†K on p0>0. Choose fixed-scale (h=L or polylog if constants controlled) **disjoint-support analysis** regular observation S (e.g. measured block means on good cells), omit every regular cell touching a retained bad site set R, include enough additional halo that regular high-complement patch Poincare holds. B selects all individual original site rows in R with B B†=I, B S†=0 exactly (disjoint from kept regular rows). This is analysis only, does not replace physical source f or gauge law. Let U=ker S, U0=ker(S,B); then U=U0⊕ran B† orthogonal. Assume actual high complement H|_{U0}≥c/h² from mixed Poincare on regular patches/partial retention. Define G_hi=P0 (P0 H P0 + I−P0)^-1 P0 (P0 projector U0). For disjoint block observations and retained identity rows P0 local (finite block support), H exp-local; at fixed h G_hi bounded exp-local (resolvent, for growing h need sharp weighted proof). No inverse of physical low H needed here.

Positive residual after observing regular S is
C_U=C−C S†(S C S†)^−1 S C = inverse of H compressed to U, extended zero (use pseudoinverse if redundant rows; orthogonal projection). Standard Schur, C_U≤C. Decompose H|_U into U0 and B† rows. Exact block inverse:
C_U = G_hi + L_b M^-1 L_b†,
L_b=B†−G_hi H B†,
M=B H B†−B H G_hi H B† >0,
M^-1=B C_U B†≤B C B†.
Thus for physical f=a² h_y(U),
〈f,L_b M^-1 L_b†f〉 ≤〈B†u,C B†u〉, u=L_b†f.
Each u_i for retained site row i is LOCAL bounded response amplitude |u_i|≤C_h a² poly(x_N), because G_hi H column exponentially local about i and bounded fixed-scale L1 norm; no low eigenvector tails, broad opposite, no response Gram division. Even if Schur M has near-zero modes coupling distant defects, inequality leaves only original physical C matrix on retained local rows. Singular fields use undivided source upper bound below; don't define inverse there.

For physical low spectral projection E_{s≤aδ}, identity C= C_obs +G_hi+L_b M^-1 L_b†, all three PSD (C_obs=C S†(S C S†)^−1 S C). Triangle on E C^−1/2 C_component f:
||E C^1/2 f|| ≤Σ_comp min(〈f,C_comp f〉^1/2, aδ ||C_comp f||).
Thus rough birth positive component above directly bounds its contribution to physical low spectral norm, with no disconnected cancellation and no mode-localization hypothesis. High G_hi term ≤aδ||G_hi f||, fixed h and ||f|| bounded gives O(aδ h²); regular observation C_obs remains actual native/analysis coarse source target. A proof iterating this decomposition across actual nested retained scales would sum direct/rough/terminal components with explicit factors; not established.

## Source-weighted bound for microscopic rare retained set
If each retained site i is assigned a core event E_i forcing local failed energy ≥A0 (symbolic one-sided action floor or actual rule), use compound energy×charge2 mark to bound original C entries as follows. C=I+K†K. For diagonal, Rows(1),(4) + energy compound gives E0 1_{E_i} C_ii≤poly a^b with b>2; coincident identity contact also rarity. For offdiagonal C_ij, original undivided polarization sum over opposite site x/e bounds |C_ij| by Σ_x absolute P(e_i,e_j;e_x)/Z (identity offdiag zero). Give BOTH core events in each Cauchy factor; if disjoint threshold plaquette sets, actual energy radii pay combined action, so a^{2b}. Close core/site distances: merge events if their core patches overlap (cannot double energy), then count only poly(width)^4 nearby j, diagonal-type a^b bound enough. Distant cores separated d≫diam C: for P(e_i,e_x) with E_i merged charge2 at i, other neutral E_j marker at j, Sites separation of i capped by d; x by min(dist(x,i),dist(x,j)). For second Cauchy factor sym. Thus x sum bound
C poly a^{2b} [(1+d)^{4−2θ}+Lbox^{4−θ}(1+d)^−θ]
(up to core diameter/poly cutoff factors).
Proof near x around i,j, use d comparability and integrate r^-θ; far |x−i|≫d both local label lengths capped d, opposite length nearest ~r, integrate r^{3−θ} to L. Sum over distant j for fixed i yields O(Lbox^{8−2θ})≈O(a^-2−o) both terms. Thus original vacuum normalized matrix quadratic with |u_i|≤a² poly:
diagonal/near clusters ≤a⁴ V poly a^b= a^{b-o};
distant ≤a⁴ V poly a^{2b} Lbox^{8−2θ}=a^{2b−2-o}.
Both o(a²) if b>2. No independent expectation or rank eigenvector overlap, no sup ℓ1 branch. Multiple row slots fixed finite per site. Product rarity requires actual distinct core energies charged once each; if event assignment adaptive, cover by deterministic core neighborhoods/energy bins polynomial overhead and bounded overlap. For event cores many/large, exact accounting separate.

This supplies deterministic physical source bridge for all truly rare retained defects with microscopic bounded/local analysis high inverse: even if their low modes have broad tails and mixed Schur, source response local because high complement excludes all retained sites. It uses no positive spectral projection derivative/Stein at microscopic birth. Remaining major issue: actual retained set R from original hard flags includes moderate defects with only exp(-cS²) probability, not all high energy rare. Need show they admit high gap with smooth observations or treat via regular/coarse iterative source; one-sided action floor does NOT automatically imply high Poincare for all such regions without a quantitative local eigenvector criterion. Growing h/coarse clipped action and regular observation C_obs still missing. Fixed native collar numerical b>2 unresolved. No score.
