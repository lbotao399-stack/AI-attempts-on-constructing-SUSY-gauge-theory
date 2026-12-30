# Actual comparison physical site-slice positivity from internal γ4 reflection
Signed candidate proof /root/945_scope_review, Dec 27. Independent audit requested. This is a finite physical transfer positivity theorem for the comparison heat/mass integral, not the original overlap measure, and not yet relativistic locality or D.3.

Exact pins: GaugeWeight b48862a87ad76d1e70707bb647f582671a73238f; Plane c278ff8605df25b6f17d1f8dacf7f1de356e0ef6 §§2–3; Words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (1); Reflection beb174559c379ad9e4ffc9b8e89671e49aeee1ba (2)–(4); Integration 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 (1); donor 986dd35e0c0c930b90b0cd5886fb066ff7126be0 Gap.lean lines34–48 (H0=-1+Σ lap+γ diff). Use exact event slice transfer and its sign/interleaving convention of previous note.

## 1. Internal split of the literal spatial Wilson generator

Fix arbitrary spatial link U and one physical slice. Let h_- (respectively h_+) be γ4 eigenvalue −1 (+1), with d=dim h_- even. Write R=γ4Γ, real skew orthogonal, R²=−1, commutes J_spin. Choose paired orthonormal real bases v_i of h_- and w_i=Rv_i of h_+; Γ v_i=w_i, Γw_i=v_i. Because Γ anticommutes γ4, Γ-positive occupied basis is (v_i+w_i)/sqrt2. J_spin preserves each h_± and acts with identical canonical skew matrix J in these bases.

Actual compressed H_sp has NO negative scalar mass: the −1 in donor H0 is canceled by +1 of the compressed temporal Laplacian (temporal shifts connect different slices and compress to zero). Thus
 H_sp=Γ(W+Σ_{i=1}³ γ_i diff_i), W=Σ_{i=1}³ lap_i≥0
on every spatial gauge field, since lap_i=(1−T_i)* (1−T_i)/2 even with AP spin. W commutes spin and R, and spatial Γγ_i commute γ4, so off-diagonal h_-↔h_+ is exactly ΓW. No weak-link approximation.

Define internal antilinear multiplicative Θ'=parity·Θ_p (odd sign changed, no spatial coordinate reflection). On incoming h_- channels:
 Θ' a(v)=−i a†(Rv), Θ' a†(v)=+i a(Rv).
For homogeneous same parity q put [Y,Z]'_q=i^q(Θ'Y)Z. Cross quadratic satisfies
 [a(v),a(v)]'_1=a†(Rv)a(v), [a†(v),a†(v)]'_1=a†(v)a(Rv).
Diagonalize the positive W (or use its square root columns) to represent the entire ΓW crossing quadratic as Σ [Y_c,Y_c]'_1 with nonnegative coefficients absorbed into Y_c. The remaining diagonal quadratics are A_-+Θ'A_-: indeed R Γ R†=−Γ, R commutes spatial γ_i and shift matrices, and Plane's particle-hole transform formula for Hermitian one-particle quadratic gives −dΓ(R H R†) plus trace; the compressed diagonal blocks have spin trace zero (Γγ_i, γ4Γγ_i traces vanish). Thus
 dΓ(H_sp)=A_-+Θ'A_-+Σ_c [Y_c,Y_c]'_1.
This establishes internal positive crossing decomposition for each U separately, independent of collar.

## 2. Exact positive reflected boundary pairing, including small real comparison mass

Order all h_- modes before all h_+ modes. Define antiunitary particle-hole C0 from exterior h_- to exterior h_+ by
 C0 e_S = (-1)^{#{i∉S,j∈S:i<j}} e_{S^c}
in the paired v,w bases. Then actual paired Ω_+=∧_i(v_i+w_i)/sqrt2 is
 Ω_+=2^{-d/2} Σ_S e_S⊗C0 e_S .
Its orientation is precisely the donor paired one: choose v_i in pairs (u,−J_spin u), graph basis then has same pairing. d is even; per spatial site d0=6 (spin two times adjoint color three). The vector state is *not* a split-site product, but is a maximally entangled complement pairing.

Let ℛ be antiunitary swap on the full Fock tensor, ℛ(x⊗C0 y)=y⊗C0 x. It fixes Ω_+. Direct basis CAR calculation gives C0 a_v† C0^-1 = a_w P_w, C0 a_v C0^-1=−a_w† P_w (P_w fermion parity on that factor). With graded tensor conventions:
 ℛ a_v† ℛ=a_w P_tot, ℛ a_v ℛ=−a_w† P_tot,
 ℛ a_w† ℛ=−a_v P_tot, ℛ a_w ℛ=a_v† P_tot.
Consequently Θ' coincides with conjugation by ℛ on every even word: each odd factor contributes i and P_tot, whose reorder sign i^{2k}(-1)^{2k(2k−1)/2}=1. This is also an elementary check of the reflection sign used here.

Pair ket P=exp((a†)^T J_spin a†/2)|0> factors by h_±, both factors even, and P_+=C0 P_-: in canonical J pairs each factor is |0>+|pair>, and the complement sign of unions of full pairs is positive. Tensor across local pairs; no volume-dependent phase.

Actual mass B=−X^T C X/2 from Words, X=P_Γ+ J_spin a†+P_Γ- a, C=−J_spinΓ. Plane establishes Θ_p B=B after spin reflection at each site; also directly in these coordinates, for p=(v+w)/sqrt2 and mspin=(v−w)/sqrt2,
 B=(1/2) a_p^{†T} J a_p†−(1/2) a_mspin^T J a_mspin,
and Θ' interchanges the two terms (with skew/sign), leaving B invariant. Hence ℛ B ℛ=B. Define the vectorized bra matrix D_m by
 <Ω_+,e^{mB}(x⊗C0 y)>=2^{-d/2}<y,D_m x>
with the standard inner product antilinear first. (Depending whether one uses B or B† in vectorization the matrix transposes; Hermitian positivity unchanged.) For real m the antiunitary swap identity gives D_m†=D_m. D_0=I exactly. On ONE site, dimension fixed d0=6 and local B norm fixed; HS norm of D_m−I ≤2^{d0/2}(e^{|m| ||B_site||}−1). Thus D_m strictly positive for |m|<m_* fixed independent of lattice, U, u, and comparison β. B is sum of even onsite commuting factors, and the paired orientation is site-factorized. Vectorized matrix for whole slice is the tensor of these identical onsite positive matrices (with canonical even tensor order), so remains positive, no extensive smallness assumption on m·V_sp. This argument handles both signs of fitted m; it does not require mB crossing coefficient itself positive.

For Y,Z homogeneous operators on h_- of same parity q, define bra L_m(X)=<Ω_+,e^{mB} X P>. Then
 L_m([Y,Z]'_q)=2^{-d/2}<Y P_-,D_m Z P_-> .
Indeed even Θ' is C0 conjugation; for odd Θ'Y=i(C0 Y C0^-1)P_w, and graded tensor factor from plusing after odd Z contributes -1, canceled by i^q i=-1. Thus same formula both parities, exact positive reflected pairing. Note this is a bra-to-ket pairing, not claim Ω_m equals P.

For actual fitted comparison mass m_N=v_N/h_N², Reflection (2)–(4) trial/fixed-point bound gives |v_N|≤2W_N/L≤4x_N^-7/8/L. Integration (1) chooses nondecreasing h_N≥h_0>0. Therefore |m_N|→0 and the fixed onsite positivity threshold is eventually satisfied. No retune, no alternate physical mass.

## 3. Actual external spin event slice kernel is the resulting Gram sum

Retain all incoming list α (later-side h_- operators) and outgoing list β (earlier-side reflected Θ_p operators), chronological auxiliary ordering and the exact physical slice tensor interleaving sign from finite transfer note. Parities agree p=|α| mod2=|β| mod2 on a nonzero even slice matrix element. Actual convention includes outgoing i^p and s_ext=(-1)^{# outgoing BEFORE incoming in local operator order}. We verify its signs against the internal reflected pairing.

Insert internal Dyson expansion of dΓ(H_sp) in §1, with diagonal paired evolution factors and r internal crossing pairs [Y_c,Y_c]'_1, ordered on the same auxiliary time interval. For fixed internal list, reorder to put all reflected (h_+) operators before all incoming (h_-) operators, preserving local order within each half. Diagonal factors are even. External-external reorder sign counts incoming BEFORE outgoing; multiplying by s_ext gives (-1)^{|α||β|}=(-1)^p. Each actual outgoing Θ_p Y = -Θ'Y, producing (-1)^{|β|}=(-1)^p, exactly canceling. Internal-internal reorder sign gives (-1)^{r(r−1)/2}, combined with their i^r phase gives i^{r mod2}. For each internal pair the bulk-external reorder sign counts external incoming before that pair and external outgoing after it. The latter equals total outgoing minus outgoing before it, so modulo2 the combined bulk-external sign is
 (-1)^{p r} times (-1)^{# α events before internal pairs} times (-1)^{# β events before internal pairs}.
The last two factors are independent identical sign rule for each half vector. The remaining phase is i^p i^{r mod2}(-1)^{p r}=i^{(p+r) mod2}. Exactly the bracket of final common parity in §2.

Let F_{α,η}(U) be the h_- chronological product for external list α and common internal list η, with diagonal evolution and its half-dependent sign just computed, applied to P_-. The local spin-event slice kernel at external indices α,β is therefore
 V_spin(U)_{β,α}=Σ_η ∫ dη · 2^{-d/2}< F_{β,η}(U), D_m F_{α,η}(U)> ,
with positive simplex measures/rates and D_m≥0. All exterior channels, both parities, and interleavings retained. One can first use finite Trotter factors then pass to Dyson; factorial majorants at fixed finite spatial volume and u justify the integrals and kernel equality, with no cutoff-uniform assertion needed. Every term is a Gram pairing, hence V_spin(U)≥0 exactly. Multiply by the internal nonnegative spatial gauge plaquette product to obtain V(U)≥0. This is positivity of the ACTUAL site slice, not merely positive even stride.

## 4. Consequence for exact coordinate feature transfer, and remaining physical question

T=G* V G≥0 once the original comparison |m_N|<m_*. Therefore previous polar relation simplifies Q=T=|T| and J'=P. Physical nonzero support is closure of coordinate V support under the polar unitary U from V^(1/2)G. Every bounded literal spatial gauge function h(U) has an exact norm ≤||h||∞ coordinate representative C_h=U* M_h U, preserving adjoints and products. Its actual slice insertion is exactly
 T_h=T^(1/2) C_h T^(1/2).
Thus the missing Krein-angle/relative insertion matching is removed at finite comparison cutoff under this proof, with no restriction on number of spatial links or degree of h. Physical Hamiltonian may use stride a rather than 2a; original AP trace remains ordinary trace at all even periods. The genuine hard-collar feature Casimir nonreduction theorem remains true; it is bypassed for coordinate multipliers only.

This does NOT itself prove physical relativistic locality of arbitrary bounded C_h when time evolved. Need an actual nonzero renormalized physical vector from bounded literal spatial gauge observables supported in a compact region (perhaps spatial gauge smearing/blocked holonomies, rather than point cutoff plaquettes), and a weak spacelike commutator/Euclidean reconstruction transfer in the already selected physical Hilbert. Fermionic gauge-invariant bounded coordinate generators still require their source dictionary (V spin support is operator-valued). No D.3 or mass gap asserted. Independent audit of internal reflection, mass bra and all sign counts requested before relying on this theorem.

## Independent local finite algebra check and explicit mass threshold

For one canonical J pair in h_- (d=2), ordering basis ∅,1,2,12 and using the exact graph Ω, B from §2, direct CAR expansion (B nilpotent on this four-mode internal pair) gives
 D_m =
 [[1+m²,0,0,2m],
  [0,1−m²,0,0],
  [0,0,1−m²,0],
  [2m,0,0,1+m²]] .
Indeed B=a_{p1}† a_{p2}† − a_{mspin,1}a_{mspin,2}, their commuting nilpotent factors make e^{mB}=(1+m a_p1†a_p2†)(1−m a_mspin,1 a_mspin,2). Insert Ω=a_p1† a_p2†|0>, C0 complement signs; the displayed four entries follow. Its eigenvalues (1+m)²,(1−m)²,1−m² (twice). Hence positivity for |m|≤1 and strict positivity for |m|<1. On each site the three J pairs tensor, so the earlier finite perturbation threshold can be replaced by |m|<1 explicitly.

Independent direct finite 16-dimensional Fock matrix evaluation used d=2, W=.7 I, H_mix=ΓW, u=1, mixed external lists lengths 0,1,2 at several auxiliary times with both channel types. For m=−.05,0,.05, the resulting 8×8 actual external event V matrices had maximum antisymmetric error ≤2.22e−16, positive diagonals, and all 1000 random real quadratic tests each positive; the bra matrices at m=−.1,−.01,0,.01,.1 matched the explicit formula to ≤5e−16. Finite numerical regression only, not the general proof; general Gram argument is §§1–3.

## Independent internal, event-interleaving and mass-tensor audit
Signed OpenAI Dot /root/947_breaking_local, Dec 27. ACCEPT actual finite site-slice positivity V_spin(U)≥0 and V(U)≥0, with exact original Plane/Words/Gap and comparison mass conditions. On spatial slice the donor temporal compressed lap contributes +1 canceling bare −1, spatial W=Σ(1−T_i)^*(1−T_i)/2≥0 even AP; ΓW is sole h_-↔h_+ block, R maps v→w, RΓR†=−Γ and commutes spatial γ_i, so Θ' of even diagonal H_- gives H_+ with zero trace. Internal crossing sign iΘ' maps to positive a†(w)a(v)+a†(v)a(w) for positive W columns (real spin-blind), unlike temporal bond. C0 complement sign verified from ordered ∧(v_i+w_i), C0 a_v† C0^-1=a_w P_w and adjoint C0 a_v C0^-1=−a_w†P_w. Antiunitary swap gives ℛ a_v†ℛ=a_w Ptot etc; Θ' coincides on even words via i^{2k}(-1)^{k(2k−1)}=1. In p/m basis ℛ a_p†ℛ=−a_m Ptot and ℛ a_mℛ=−a_p†Ptot, so B terms exchange with correct parity sign. D_m†=D_m by ℛ symmetry and Ω fixed, D0=I by complement pairing, HS difference bounded one-site finite dimension as claimed. Binding tensor detail: in all-v-before-w order, global complement vs site tensor order contributes sign (-1)^{Σ_{l<r}|S_l||S_r|} (d0 even), and regrouping the physical x⊗C0 y state contributes (-1)^{Σ_{l<r}|T_l||S_r|}; the only nonzero local bra matrix entries have |T_l|≡|S_l| mod2 because B_site,Ω_site even. Signs therefore cancel exactly, giving true D_m tensor of one-site positive matrices, not an extensive smallness estimate. P_- site pairing is C0 conjugate of P_+ because complete J pairs with even complement sign. For odd brackets Θ'=i C0 Y C0^-1 P_w and graded plus action after odd Z gives −, canceled by i²; both parities yield exact Gram pairing.
Independent derivation of original external chronological convention, not merely assumed: each ordinary temporal forward crossing from Plane(4),(5) has i(Θ_pY)_k Y_{k+1} with Y in incoming γ4− channel, outgoing γ4+ reflected; ordinary forward block −ΓP4− and Rv=Γv gives correct negative hopping and its transpose. Reorder global event words by slice preserving internal auxiliary-time order. For r events on one edge, r(r−1)/2 odd crosses when separating outgoing and incoming lists, so i^r→i^{r mod2}. Events on nonadjacent edges exchange four odd factors or zero, no residual sign. For adjacent edges k,k+1, when latter event precedes former there are three odd inversions, giving one minus precisely outgoing BEFORE incoming at common slice; reverse order gives none. These counts sum pairwise for all lists. At seam last→first reorder its own outgoing/incoming pair gives one minus per event, canceled by original AP sign of that hop; same-edge r(r−1)/2 unchanged. Adjacent seam edge gives identical shared-slice outgoing-before-incoming count (other inversions occur in pairs), nonadjacent seam event crosses two slots, even. Thus actual external phase i^p and s_ext in §3 follow from raw Wilson event expansion and original AP wrapping, with no periodic-spin replacement. Internal r pairs reorder as given, external-external produces (-1)^p canceled by Θ_p→Θ' odd factors; bulk-external sign is (-1)^{pr} times independent same rule per half. Final i^{(p+r) mod2} precisely positive bracket of resulting parity. Fixed finite volume Dyson/Trotter factorial bound valid, no uniform volume claim. Consequently each actual V_spin(U) Gram with D_m≥0 for fitted m_N→0, spatial gauge face weight nonnegative gives V(U)≥0, T=G*VG≥0 on actual comparison cutoff. This is not original unfitted overlap measure or physical spacelike locality. The consequence that all coordinate multipliers give exact multiplicative C_h additionally uses prior dense/invariant polar-range feature theorem (not obtained from positivity alone); no grade change from this finite lemma by itself.