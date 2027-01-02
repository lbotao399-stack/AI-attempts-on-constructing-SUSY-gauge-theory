# Literal auxiliary word dictionary and fine-guarded same-metric heat startup

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), PR [1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639), Step 05 / U05. Human operator Li Botao; OpenAI Dot, 2 January 2027. Target head `886cfeabfa1d5407e5c06ebb1895c4e19ae4b608`, research input `efa38049a1b4191cabece8660b2b4a24063448e4`. This follows the original **same-metric** two-fit route; it does not invoke the optional modified-metric route. Finite polynomial identity and same-label top scalar registration, not the entire marked quantitative comparison or a score change.

Use [literal target auxiliary source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ce40323324dbb3897467e97e394b13cbe824d3/n1/research/target_reconstruction_20261230/TargetReconstruction/Statements/Auxiliary.lean), [original native heat state](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/efa38049a1b4191cabece8660b2b4a24063448e4/n1/research/overlap_adjoint_20261205/overlap_gram_heat_dec25.md) (Heat blob `811a954fedcb13e86aaf8f6061994c41a71e7e8d`), [raw occupied words](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/efa38049a1b4191cabece8660b2b4a24063448e4/n1/research/overlap_adjoint_20261205/overlap_occupied_words_dec24.md), [existing centered mass contact conversion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/efa38049a1b4191cabece8660b2b4a24063448e4/n1/research/actual_Step05_affine_Pf_contact_and_retained_comparison_20261231/actual-centered-heat-affine-additive-Pf-contact-reflection.md), [old paired top source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bd266b56f3c02ccce511537689ba26c5f49a260f/paper/reviews/target-ratio-two/actual-heat-comparison-even-charge-all-array-top.md). The heat time s is the occupied/Fock time; the literal raw auxiliary time is u=2s.

## 1. Direct finite full-word formula in the literal spin convention

Let Ddim=12N^4 be the number of mid fermion components. In this paragraph C is the literal Paper.chargeConj on all components, Gamma is its gammaFive, J=-C Gamma, and H is the literal Hermitian Wilson matrix on the actual mid links. In particular J is minus Paper.realForm with the explicit spin definitions. C and J are real skew unitary matrices, square to -1, commute with Gamma, and H J=J H^T by quaternionic symmetry. The spin trace of H is zero. Put

    R=e^(2sH),   D=(P_-+P_+R)(I+R)^-1
                   =(I+Gamma tanh(sH))/2,
    P_±=(I±Gamma)/2.

R positive and quaternionic, D invertible for finite s (the norm of tanh is strictly less than one). Let a,a† be annihilator/creator columns in the true exterior order, and define

    v=Gamma_exterior(e^(sH)) P_pair
      =exp[(a†)^T R J a†/2] |empty>,
    X=P_+ J a†+P_- a,    L=a+J a†=X-C^-1 X†.

The filled-plus bra Omega_+ uses the ordered paired basis from native Words, so X† annihilates that bra. These columns have {L_i,L_j}=0 and {L_i,X†_j}=delta_ij. The pair state satisfies a v=R J a† v, by moving a through the even quadratic exponent. Thus L v=(I+R)J a† v, and

    X† v=B' L v,
    B'=-J(P_--P_+R)(I+R)^-1.

Indeed X†=P_+ J a+P_- a† and J R J=-R^T. Use R^T J=J R and P_± commuting with J to transpose B'. The identity

    (I+R)^-1(P_--R P_+) = (P_--P_+R)(I+R)^-1

holds because both sides equal (I+R)^-1-P_+. It gives

    (B')^T = C D.                                                    (1)

If Z_v=<Omega_+,v>, annihilation of the bra by X† and the mixed CAR now yield the normalized native two-letter matrix g_{ij}=<Omega_+,L_i L_j v>/Z_v with g (B')^T=I. Thus the native field rows i L have contraction -g=-(C D)^-1, precisely the ordered Berezin contraction for the positive exponent. This proves the whole ordered Wick formula, not only the two-point expression: replace the last L by (B')^-1 X† on the ket, anticommute this X† through the earlier L letters to the bra, and use the mixed delta for each removed occurrence. The signs are the ordinary ordered pairing signs; the uncontracted X† vanishes. Induct in word length, with odd words vanishing. No independent auxiliary copies for different fields.

For the constant, (Z_v) is the Pfaffian of the positive quaternionic plus block R_{++} J_+ in the paired orientation of Omega_+. Hence Z_v=sqrt(det R_{++})>0. Also det(P_-+P_+R)=det R_{++}, so the standard Pfaffian ratio Pf(CD)/Pf(C) is sqrt(det D) on the real analytic branch from s=0 (no finite-s zero). The literal auxiliary scalar is

    k=auxWeight(2s,V)
      =2^(-Ddim/2) sqrt(det(I+R)) e^(-s Tr H/2)
      =2^(-Ddim/2) sqrt(det(I+R)).

Therefore

    Z_v = 2^(Ddim/2) k Pf(CD)/Pf(C).

Combining with (1), for every ordered raw Grassmann polynomial A, including gauge-dependent coefficient functions held fixed at V, the exact native value with iL insertions equals 2^(Ddim/2) times its literal weighted Berezin value divided by the fixed Pf(C) orientation. This is one common field-independent normalization across all words and vacuum. In particular no adjoint color frame or overlap inverse is used.

The relationship to the original Heat(1) split is exact:

    k = 2^(-Ddim/2) exp(s Tr|H|/2)
                        det(I+exp(-2s|H|))^(1/2).                    (2)

This follows by scalar log cosh decomposition in the actual spectral basis. The extra determinant in (2) is the finite heat excitation contribution in converting the whole native ket to the raw Gaussian; **do not multiply it onto the native excitation state a second time**. If one works in native occupied variables, the exact state is exp(s Tr|H|/2) exp(D_s) Psi_Pi, with both signed same-type excitation tensors as in native Heat(1), and only the one extracted scalar. If one works in the literal raw auxiliary variables, keep k and D together. They are two exact representations of one entire functional, not two factors to be combined.

For centered e^{mB}, use the existing exact contact conversion in the cited main source: |m|<1, additive mass M=m/(1-m), vacuum multiplier (1-m)^(Ddim/2), and the whole ordered T_m contact map with surviving field scale (1-m)^-1, pair kernel m C^-1/(1-m), with correct order signs. This map intertwines the literal anti-linear reflection and has no cross-half contacts. The gauge-independent scalar in this map joins the same single compensation ledger. In particular renormalized raw bilinears need the deterministic affine identity contact (not a discarded factor of -6). No repetition of that proof is claimed: the result above provides a short direct zero-centered-mass field-order derivation and numerical independent check of its raw/native convention.

## 2. Fine guard for the actual top source

The four-face MID estimate itself is already established source-only in [the actual hard-two MID manifest](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/efa38049a1b4191cabece8660b2b4a24063448e4/n1/research/dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/Step05-actual-first-hardtwo-MID-no-seed-native-source-manifest-dec31.md). The free-word calculation below is an independent finite check, not a claim of new four-face geometry. The specific use here is to lift every heat-shell support into the existing fine test and K roster, without claiming a same-tree no-seed condition merely from four-face curvature.

The actual raw fine positive gauge law has fixed smooth cutoff and true fine plaquette good predicates at its chosen startup threshold t (up to its specified fixed geometry constants). A mid link of the fermion is the product of **two actual positive fine links** from fineSite(x)=2x+1 to fineSite(x+e). For each mid oriented plaquette, its closed boundary follows the two-step path (mu,mu,nu,nu) and reverse of (nu,nu,mu,mu). Exchange adjacent mu and nu moves four times. Each such exchange introduces the elementary fine plaquette conjugated by the entire actual preceding path: if P_i,P_(i+1) are the two full paths, P_i P_(i+1)^-1 is this transported fine plaquette, with the same suffix canceled. Their products telescope to the exact mid plaquette. Unit transport preserves the chord norm, so

    ||1-V_p|| <= sum_(four actual fine faces p') ||1-U_p'||.           (3)

For adjoint chords the identical product argument applies; if converting fundamental to adjoint, conjugation on a Hilbert-Schmidt matrix gives the additional factor at most two. This is a bound on the actual two-link regulator, regardless of torons. It does **not** identify a complete coarse flag set from a single fine plaquette or replace any actual geometry test.

Choose the native heat short-shell read ball, including all root paths, incident row/coefficient arguments and elementary mid face strips needed to straighten its links. Lift **every** such mid read to its genuine two-link fine path, and all needed mid faces to the four fine faces in (3), including all conjugating prefix reads. Before hard-two integration define the short heat guard to be the conjunction of the **pre-existing fine plaquette good tests** on this complete lifted set. These are actual original tests, not a separately tightened mid threshold or a newly sampled flag. If the guard holds, the relevant mid faces are bounded by a fixed multiple of t by (3); apply the original weak trace and heat-excitation estimates with that harmless multiplicative constant. If it fails, an actual existing failed **fine** test in the complete support has its assigned original flag/owner. If the test protocol assigns the failure at a nearby root rather than the exact face, include its actual assignment path and halo in the read support. A failed test outside the original retained roster would be a missing prerequisite, not an authorized new rare event; the guard here is taken with the original full startup tests before dropping unused reads.

**Geometry failures are different.** A short shell is retained only when its whole straightening box has a true injective lift and the original fixed path/halo geometry is defined there. This is a deterministic lattice-size/index condition, not a plaquette failure. Shells failing that condition are moved to the exact long-shell tail and keep their AP signs and all reads; no fine flag is inferred from geometry. For example choose the short maximum B_*=min(b,floor(N/C_geo)) with C_geo large enough for every actual lifted box. The genuine fixed-period cutoff chronology has x_N comparable to the sum of log ratios and hence O(1+log N), while b=ceil(log x_N)^2=o(N). Thus B_*=b for all large cutoffs in the named ordinary schedule. If a different actual chronology lacks this inequality, the tail estimate must be checked with B_*, not asserted from b. At the top scalar on the whole torus there is no half-plane side-margin guard. The much later half-word transfer has its own actual buffer condition. Crossing an AP seam in an injective local lift is not a failure of the color plaquette guard; the fixed spin hop signs are retained, and zero-winding closed traces have sign product +1.

## 3. One exact old packing registration, no duplicated flag or scalar

Use the native scalar s Tr|H|/2 with the true grouped polynomial and local bound from Heat §§2–3, not the raw k as an extra scalar. Write its identity-subtracted shell terms as l_r, retaining literal shell/root/support labels. On admitted physical support, the first color derivative at flat is zero for each gauge-invariant trace. In a protected lifted good box, the root-frame weak estimate and t-weighted derivatives of the true local shell give O(s polynomial(b) t²), *without* subtracting its quadratic. The factor four from (3) merely enlarges a fixed constant. The exact long-shell bound uses the grouped signed operator power and the reserved exponential path rate; the B_* restriction above determines its endpoint. All long roots whose support includes an old flag retain its actual flag read and assigned support; no deletion of their winding or their old labels is made.

Split the complete scalar exponent by its actual binary lifted fine guard G_r:

    sum_r l_r = sum_r G_r l_r + sum_r (1-G_r) l_r.

This identity holds on each actual configuration, not merely after averaging. Good parts are the new ordinary scalar labels on their complete lifted supports. Failed parts are retained *without* Taylor truncation; every one hits a genuine old assigned flag (the geometric long cases already excluded). The original startup disjoint K packing assigns each actual fine flag to one selected old component. Form the intersection graph of those selected old supports and the failed scalar read supports, enlarge each by its actual determining halo, and make one joined entry per connected component. Every failed scalar vertex has a witness in a selected old component. The union carries only the union of the old assigned sets; retain the original predicates, original old factors and their order within the joined entry, recording each failed scalar exactly once. Its extra factor is exp(sum of its attached failed l_r values). Distinct resulting components are disjoint by the actual support graph; splitting into the recorded old vertices recovers the old packing and scalar labels. Thus this is a weight-preserving registration of the original exponent on every branch. No old K factor is multiplied again, and no old regular factor that misses a new anchor can be deleted. If enlarged support changes an old regular good mask, keep its missing summand via the exact support identity of the January 1 corrected anchor proof; do not recompute the old guard on the enlarged cover and discard its difference.

The number of short trace roots whose actual lifted read/halo meets a prescribed fine flag is at most C(1+b)^4, because a mid root lies within O(b) fine lattice distance of the flag and the number of sites in a fine ball of radius O(b) is O(b^4). Grouped shell coefficients and the spin-color trace are bounded in sum by C s per root on the entire native regular support. Thus m distinct old flags incur total extra scalar price at most exp(C s(1+b)^4 m). This is exp(o(S_y²)m) for s=b and S_y=exp((log log y)^2). It is absorbed by the preassigned **old** seed reserve exp(-c S_y² m), not a second rare probability. On long attached supports the original reserved exponential weight pays the root length and the actual retained flagged witness. The bound is a positive majorant only; it does not duplicate factors in the exact representation. On admissible real support the heat excitation tensors and their ordered hybrid differences have the original grouped e^-cs bounds; on a failed heat short read they join the same actual supports/flags in their original excitation/repair order, not a separate physical rare event. The same-root scalar multiplier commutes with those exterior factors. This uses the native Heat(4) expansion and its old charge-projected repair rule, not an independent random frame.

At the finest actual two-link law, the ordinary heat trace input therefore has the old enlarged rough-top bound y^-1 S_y^K after one identity scalar extraction; choose finite K after the polynomial(b) losses, before delay. Its excitation and centered mass are the separate original ordered even (including ±2 charge) inputs. The good scalar need not have zero Hessian, and **must not** be moved into a different stationary metric if one invokes the old same-metric two-fit theorem. Both physical and auxiliary use the original complete top fine coefficient roster, adding these new heat labels with zero coefficients in the physical case, and the common reference geometry. The hard-two conditional pushdown is legitimate after this exact registration because it is an equality of full undivided fine integrands, not a postulated coarse weak-flag implication. At fixed V the unsplit heat scalar/ket is a spectator in the fine conditional gauge integration, preserving its own complete normalization.

This is the local top source/guard registration. The exact enlarged old packing must still be inserted into the actual first numerical mixed component producer and its protected/rough tests, with the actual existing seed scalar reserve, normalized joint integration and complete low-jet recovery for the **same** first mixed action. The fixed finite-prefix regular/forced cap adapter and actual first mass-slope proof explicitly leave these physical input/output bindings; they are not supplied solely by this algebraic registration. The downstream same-disk ordinary two-fit and fixed-period marked retained comparison still require their full actual same-history source laws. No unconditional Step05, no rubric change.

`verify.py` checks 1,280 raw/native heat word coefficients with the literal C/Gamma spin convention (including odd words), and `verify_guard.py` evaluates the exact noncommuting fine path product identities by free-word cancellation.

## Handoff and evidence

Task: referee-read Step05/T05 paired normalized auxiliary comparison (referee packet #1639 and flagship #2574), literal adjoint overlap on doubled hard-two fine gauge links, fixed physical period, no assumed mass gap. Human research owner: Botao Li. AI author: OpenAI Dot/Codex research subagent, with separate OpenAI root mathematical and replay review (same provider, not a cross-model or human referee acceptance). New branch based on main `4bdfc2e66e84f2767eaf084ee90b821a5eedc810`; mathematical source pins in the text remain immutable. Commands actually executed: `python verify.py` and `python verify_guard.py`, both exit 0. Root independently checked exact transpose and determinant identities and all word normalization powers, then reran both checks with exit 0. No milestone or score changed. Next required estimate: actual first selected protected/rough mixed source numerical producer with literal per-key E/S amplitudes and unchanged single normalized joint marginal, and actual full first output jet recovery on both fitted histories.
