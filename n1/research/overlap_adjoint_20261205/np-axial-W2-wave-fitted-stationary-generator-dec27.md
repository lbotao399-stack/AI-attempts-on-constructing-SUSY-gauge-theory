# Actual ideal W2 wave fit, marked stationary source and signed unit axial generator

Research-only. This concerns the admitted unmasked stationary cover of the same overlap construction. No physical NLO value, grade or repository change. Companion proof np-axial-W4-admitted-stationary-source-limit-dec27.md establishes convergent classical/projector source rows and tree Gaussian primitive W4, including harmonics. This note derives the two-slot contribution, exact quadratic graph formula, actual marked source fixed point, and distinguishes a unit phase endpoint from Running's Pole coefficient.

## 1. Pinned sources and complete quadratic graph

Use Mixed blob 0acf56e684731b3bb5b6cabfb00e02c4c1bd8326 (1),(5), Loop adfd5193f2963937adb8c996f1ea587c3362ee59 (1)–(4), Wave 98e52052436fd601bd05b5449c38bdfced0c89c0 (1),(3),(4), Running fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 §4 (8)–(11) and Closed Pair items1–4, Pole 4aeccfbd196154aa6a6885ee2e334b5fca5e0674 §3, Words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (1),(2), Stationary be6db9289afcec35ad04616a858153b785a437dd (1)–(4), Curved c538a7143c6f641ae5ad171ee5424b01d4a746b8, Rectangular 99ccc444c8cc938df7160bc6f07061d8c77ef898 (3)–(8), Bands f7332454fb005e30cec2a97a8cb97eaced2631b5 (2)–(5). All fetches matched immutable pins. See previous note for November exact PDF pin and classical convergence.

Let A,B be commuting real link variations in the fixed fine tree slice at coarse identity. The full incoming stationary occupied projector ℙ_f is defined by curved reference P_f and degree-one/two graph C_f=(1−P_f)G_f P_f. At identity G=0, graph coordinate expansion of projector is
 ℙ_f=P_f+C_f+C_f†+C_f C_f†−C_f† C_f+O(a³).
This is the orthogonal projector of range(P_f+C_f) using inverse of P_f+C_f†C_f on its occupied range; all terms use the same actual path field. Thus for two derivatives
 (C_f)_{AB}=Q_f G_{AB}P_f−P_{f,A}G_BP_f−P_{f,B}G_AP_f+Q_fG_AP_{f,B}+Q_fG_BP_{f,A},
 (ℙ_f)_{AB}=P_{f,AB}+C_{f,AB}+C_{f,AB}†+C_{f,A}C_{f,B}†+C_{f,B}C_{f,A}†−C_{f,A}†C_{f,B}−C_{f,B}†C_{f,A}.
Here G_{AB} includes the actual curvature/path endpoint derivative, not only its formal quadratic coefficient. The bare reference second derivative follows either Wilson spectral contour or sign Hessian including both ordered vertices and same-link contact; smooth reference uses covariantized free involution and the same contour, including the second path derivative. These formulae ensure all projector normalization terms and cross terms retained.

On the punctured domain use D_f=P_-+Γℙ_f, K_f=D_f^-1−I. Chain centered substitution gives the exact pure output K_c=S K_f S^T in spin-blind real column convention, with right transpose carrying the original link sign phases. Write * for analytic adjoint in Fourier. The full derivative is K_{c,A}=S_A K_f S*+S K_{f,A}S*+S K_f S_A*. The full quadratic Hessian has nine terms:
 S_AB K S* + S_A K_B S* + S_A K S_B*
 + S_B K_A S* + S K_AB S* + S K_A S_B*
 + S_B K S_A* + S K_B S_A* + S K S_AB*.
No omitted transport endpoint Hessian. Then
 (D_c)_{AB}= D_c K_{c,A}D_c K_{c,B}D_c+D_c K_{c,B}D_c K_{c,A}D_c−D_c K_{c,AB}D_c,
 (ℙ_c)_{AB}=Γ(D_c)_{AB}.
All these products at identity and both field orientations. This computational form is used away free p=0, where K has a pole; the actual Curved/Rectangular projected graph derivatives have the analytic continuation through p=0, not termwise inverse K.

The output graph Y relative fixed occupied H=P_c(0) equals Qℙ_c H(Hℙ_c H)^-1 on the range H. Since H∂ℙ_c H=0 at identity, the linear and quadratic graph derivatives are exactly
 Y_A=Q(ℙ_c)_A H,   Y_AB=Q(ℙ_c)_AB H.
The inverse block correction first enters cubic here. Coarse B fixed identity means outgoing stationary curvature graph subtraction has no fine-noise derivative. Thus Mixed W1 exterior is E(Y_A), W2 quadratic exterior is 1/2 E(Y_AB). With covariance C_id on actual fine tree slice, primitive two-slot Q_2=1/2 E_Z E(Y_{ZZ}) and Q_4=1/2 E_Z E(Y_Z)^2. No conjugation in the Gaussian Wick, exactly Loop(2). This formula and previous W4 sign audit include all leading unmarked graph pieces.

## 2. Occupied scalar and wave terms at weak order

Mixed(1) has scalar I_s−I_{s+1}+logλ−logλ(1,1)+u_f S_cl; its constant/linear terms vanish (scalar linear color vector impossible). Scalar quadratic survives as vacuum/gauge scalar, but the normalized occupied logarithm [ ]_{>0} deletes it. At this weak grade it cannot multiply a two-slot linear term in a second-order cumulant because its linear part is zero. At next grade it may enter via gauge/source response; do not delete in actual interacting measure. The wave multiplier's filled-line scalar derivative dim G_+/2−Tr(H A0 H) from Wave §2 is similarly a source-independent constant at the flat fit. The output graph derivative D_w(p)=−(1−H(p))P_+H(p) is exact (Wave(3)). Multiplying an existing weak-order W4 by a wave shift of weak order2 costs the next weak grade, so no direct W4 modification here.

Marked axial *closed* pair must not be simply omitted: Running §4 Closed Pair gives each root's flat scalar constant c (not individually zero), subtraction on original masks, first gauge derivative zero by color, and marked degree2 scalar Σ. In Loop(1) its closed contribution occurs in both T(WF) and (TW)(TF), hence cancels. In Loop(2) it changes W2 exterior degree0 only and leaves W1 unchanged. In Pole normalized source quotient it cancels. This is a separate exact argument, not a symmetry of arbitrary source-labelled spin-only tensors.

## 3. Ideal stationary W2/W4 and actual wave fit

Use β-rescaled unmarked W, with scalar ratios β_j/β_{j+1}→1 in every fixed age. Denote stationary cover linear transfer blocks T_{ij}, output i/input j slots. Four-open T44 has norm ρ4=CL^-2<1; T24 includes all one internal pair contractions of inherited W4, bounded at smaller rate. W2 cannot feed W4 in the unmarked linear transfer. The coefficients Q_4^*,Q_2^* are complete ideal Gaussian primitives above. Q4 stationary existence was proved in companion note. For Q2 use Stationary degree-two map (3) contraction CL^-3 with continuous forcing from degree1 graph, classical gauge second response from Proposition18.2 (r3 and stationary Hessian), Bands and Curved link derivatives. Triangular finite-age truncation as before gives convergent G2, hence full projector Hessian and Q2. All occupied scalar conditions remain as in Mixed. No claim actual cut/mask correction matches this ideal at NLO.

Define J(X) by ∂_μ X(0)=J(X) T_μ, T_μ=P_+∂_μP_M(0)P_-, for the neutral projected two-slot symbol. Lifts/Loop(4) give X(0)=0 and only one real derivative coefficient. Wave normalized test W_qf has W_qf(D_w)≈−1 and J(D_w)=−1 exactly. Let
 Π_q X = X − D_w W_q(X)/W_q(D_w).
Then the **actual prescribed ideal wave-fit** stationary recursion is
 W4*=(I−T44)^−1 Q4*,
 W2*=(I−Π_q T22)^−1 Π_q(T24 W4*+Q2*),
 ζ* = −W_q(T22 W2*+T24 W4*+Q2*)/W_q(D_w).
These equal Loop(3), including W4→2 contractions. Loop(4) establishes contraction ≤C(L^-1+L q_f)<1/2 in zero-test two-slot space after the admitted L,q_f choice. Thus fixed point and finite-age convergence follow; norm βW bounded. Formula is signed, not positive norm and no artificial bare wave subtraction.

For fixed finite q_f put V=T22W2*+T24W4*+Q2*. Then
 J(W2*)=J(V)+W_qf(V)/W_qf(D_w).
Because symmetric finite difference has error O(q_f²) relative to derivative with uniform third Fourier moment of projected symbol, and W_qf(W2*)=0, |J(W2*)|≤C_L q_f². The exponential Loop norm pays a third moment in a smaller rate (no mask issue in this ideal cover). Uniform admission q_f≤e^-L and contraction imply Π_q→Π_0 on these local symbols and stationary solutions converge as q_f→0; at q_f=0 fitted J(W2*)=0 exactly. Hence **the fitted ideal W2 derivative cannot cancel a finite nonzero W4 unit-phase contribution in the zero-wave-momentum limit**. This statement includes primitive Hessian, occupied scalar cancellation and inherited W4→2 through the *actual ideal* wave fit. It does not evaluate W4 or imply physical protection.

## 4. Complete unit Ward generator and native phase normalization

Use exact Words source X=P_+J_spin a†+P_-a. Number phase B_F=dΓ(F)−Tr(P_+F) gives e^{i a B_F} on the ket and transforms source X by e^{-iaFΓ} inside normalized bra expectations (bra phase canceled). For linear F=x_μ, using F=i∂ in Fourier, B_+=(1−H)FH=i(1−H)∂_μ H, B_{--}=HF(1−H)=−iH∂_μH and B_diag the two preserving blocks. At zero momentum B_+=iT_μ. At first weak order unit connected tangent e^{-W} B_F e^W = B_F+[B_F,W].
For W2=E(C2), its two-creation component is E(Q[F,C2]H)=E(iQ∂_μ C2 H). Since C2(0)=0 and ∂=J T, relative to B_+ the coefficient is exactly J(W2). B--/W2 is scalar, canceled by normalized ket; B++ commutes. For W4, B_diag gives four creation mark (retain), B-- double contraction gives exact E(−C B-- C) for each primitive/age plus Tr_H(B--C)E(C) (color trace vanishes), as independently audited. That two-slot functional is denoted R4(W4), relative to B_+. Hence direct two-slot unit phase amplitude in β units
 L_phase(q_f)=J(W2*)+R4(W4*),    lim_{q_f→0} L_phase=R4(W4*).
The four-slot commutator mark is part of the full tangent even though not a P3 read.

Native Running(8) gives g=(i/2)γ_μγ5 in D response. For Γ=γ5 in the declared native spin frame, the general source graph projection C=(1−H)P_-δK P_+H with δK=−D^-1 g D^-1 gives at p=t e_μ, t→0, C→−T_μ. Indeed D^-1∼−2iγ_μ/t, (1−H)P_-∼−tT_μ and P_+H∼tT_μ. Thus F_a(0)=−T_μ, unit number generator B_+=iT_μ, and iB_+=−T_μ matches native axial parameter. Relative scalar L_phase is identical in this convention. A native gamma fixture directly checks C(p)/T projection =−.99750208264, −.999975000208, −.999999750000, −.9999999975 at t=.1,.01,.001,.0001. No change of sign or factor from physical Σ/mass convention. This fixes the unit phase read, not the actual transferred marked source amplitude.

## 5. Exact full Pole cancellation of the unit phase family

At flat neutral ideal ket, constant number covariance gives {K,Γ}=0 for the normalized centered two-source K (unmarked W has equal particle/hole types). For the linear local phase on the ket, X→e^{-iaFΓ}X and Γ^T C=CΓ in the native charge convention. Therefore K_a=−i(FΓK+KFΓ)=−K_p Γ. This is exact for the source-phase family (including W2/W4), not just free propagator. With D=(I+K)^-1, the centered contact implies ΓD+DΓ=2DΓD. Hence
 D_a= D K_p ΓD = D_p Γ(I−2D).
For a weak perturbation parameter ξ, R=∂ξ D|0=−D0 δK D0,
 R_a=R_p Γ(I−2D0)−2D0,p ΓR.
At p=0, D0=0 and R(0)=0 by Pole/Running neutral symmetry. Taking their known analytic/pole extension gives exactly R_a(0)=R_p(0)Γ, no neglect of centered contact. Running(9) test therefore cancels: Tr[−2iΓγ_μ R_a+2iγ_μR_p]=0 by cyclicity and Γ²=1. This proves the full *unit phase* Pole correction is zero even though its direct two-slot amplitude L_phase need not vanish. The cancellation includes internal pairings of the four-slot marked commutator and regular source leg corrections, so it is not a direct W2/W4 P3 cancellation.

If one normalizes this unit phase mark to unit full P3, a factor 1−β^-1 L_phase changes the combined Pole coefficient by −L_phase (Running(9) first bullet). Thus for a pure normalized Ward phase model the signed local endpoint p_a^Ward=−L_phase, reducing to −R4 at q_f→0. It would be false to identify this with the actual Running p_a without checking marked transport map defect.

## 6. Exact actual ideal marked source criterion and remaining coefficient

Running(11) refers to the *marked axial column* evolved by the same prescribed Loop source recurrence, not automatically the unit phase. Let F^a_s(B) be the stationary open two-slot axial column of Tree (with L^-1 child sum and signed averages). Its actual primitive at coarse identity is obtained from exact differentiated transfer ends (Rectangular, Curved) and as in Loop(2). Write F^a(Z)=F0+F1(Z)+F2(Z) at homogeneous fine-noise orders. Then
 Q^a=[E F2 + E( E(Y_1) F1 )]_{>0},
with Q4/Q2 from §1. F0 extracted before integration; no disconnected F0 terms or marked closed scalar repeated here. The F1/F2 open pair derivatives include both endpoints, incoming gauge/graph jets and compression inverse. This is just the coefficient of a in Loop(2), retains actual positive exterior ordering. F_s stationary convergence follows from Tree uniform curvature derivative contraction (its axial version in Running §4 Slots). Thus Q^a stationary exists under the same admitted ideal hypotheses; no actual physical marked equality inferred.

Write ℓ3 for exact full constant P3 reading normalized ℓ3(F^a)=1 and Π_a X=X−F^a ℓ3(X). Define connected product S(W,F)= [T(WF)−(TW)(TF)]_{>0}, all internal contractions in original spin order. Then exact β-rescaled stationary marked model is
 V_a*= (I−Π_a T)^−1 Π_a[S(W*,F^a*)+Q^a*+ζ*D_a^w],
with α_a*=ℓ3(T V_a*+S(W*,F^a*)+Q^a*+ζ*D_a^w). Here T includes L^-1 child sum for marked output, not unmarked counts. T on four slots has CL^-3 contraction, two-slot zero-read has C/L; triangular four→two bounded. Running §4 Wave gives D_a^w constant read −1; its kernel is exact wave derivative of both open ends. This formula includes true marked source fit, not an arbitrary phase mark. Pole §3 paired with Running(9) then defines the full stationary local coefficient
 p_a*=P^a(W*,V_a*) from the full weak derivative of normalized centered two-source K with tree parameter a.
This is a signed, finite stationary criterion (primitive graph Hessian, covariant source endpoints, four-slot internal contractions, wave fit and source fit), with absolutely convergent age sums under Loop(4). It is not numerically evaluated here.

A useful comparison target: define Δ_map as actual **unnormalized** marked tangent minus unit phase tangent, including its leading regular shape, all source transport differences and weak order connected terms. The local phase through each centered chain has derivative defect δS=F_c S−S F_f (wave commutes with number phase). At fixed finite ideal history this hits external legs; on a centered smooth column principal flat derivative vanishes, so every second-grade map term has at most one external soft pole after this factor, or two source insertions with derivative removing one pole. Internal conditional gauge covariance is bounded on actual tree slice, all internal |k|^-1 or |k|^-2 poles integrable, as in Pole §3. This gives a concrete full Pole-zero comparison target; do not assume the actual accumulated marked/placed tangent equals this formal map family or that its P3 vanishes. A four-slot mark can have zero full Pole yet nonzero direct P3. Even granting full Pole(Δ_map)=0, source normalization of the actual combined mark gives
 p_a*=−[L_phase+ℓ3(Δ_map at weak order)].
If full Pole defect is nonzero, add that exact signed response. The coefficient ℓ3(Δ_map) with actual source paths/normalizations (and, separately, actual-vs-ideal source placement and primitive axial running) is the remaining endpoint supplier to identify p_a with −R4. Wave fit alone only proves J(W2*)→0, not ℓ3(Δ_map)=0 or physical NLO.

No one-loop exactness or beyond-all-orders claim follows. The complete ideal signed generator criterion and source fixed point are now explicit, including which quadratic graph/scalar/W4 terms survive.
