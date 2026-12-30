# Actual SU(2) port: constant paired cue, exact tanh-filtered overlap, and the compatible EXACT occupied projection source

This is an exact source-level mathematical theorem on the native author's actual SU(2) port, not a generic filter approximation. It resolves the candidate cue-integration cancellation and identifies what physical input the scalar UV route actually represents. It does not identify the different UV20 noisy odd map with the native ratio-two/deterministic map; no paper score or independent kernel result.

## 1. Exact source pins and constant-pair observation

The following actual assembled source SHA256 pins are from the shared original author-port checkout:
- YM/CF/Matter/Pair.lean 5cf24fe1b61480d602ee633ae06fb8367e551d63a6adf55b28552f1c6e7b0ea3
- YM/CF/Lattice/Slow.lean a5be03a36afa4f817d173e16a957045f31154a60ac2618a0521e1bd13fa2d2f7
- YM/CF/Phase/Design.lean a88865829b516d5d88f4da5f374b78f464970477f2ac8779097503920e4c69c2
- YM/CF/Phase/Bridges.lean b7c67011bd34d1e8fa16da3be30ac7dd9a20d23dbfbc1739be62cb3bd06d9f86
- YM/CF/Ave/Silk.lean e070954743a8d419117c1edd3c522badcbc3ee2c345815fc23d56d473a0d906d
- YM/CF/Maize/Peak.lean 1899b7b3c7d646247b6ad6c32f139f54d91e028245d2eedfd278b60d10dcc14c
- YM/CF/Gully/Fibre.lean e2ac62f38a8ef3f95d0da8fcd522b0d7b8b61bdc779aabe2239ae362119fbcd3
- YM/CF/Gully/Depth.lean a45d38215707141f28f8570e93fa441dbd47c68346f81c753a4ffc58040c8fa5
- YM/CF/Petal/Cabin.lean f5d54957fbe634d8ed09227e1a183de74068f9da63322c64993e0d359984f0f9
- YM/CF/Phase/BaseState.lean 1869e932d5c18e758ef900ac2842be6d92cb922aa91b6929eeafd44c0c9e30f1.

Matter/Pair explicitly says adjoint SU(2) has a CONSTANT invariant symmetric form, unlike the generic SU(5) interface. Its actual definition is pairM(_u)=pairing, with pairing=[[0,0,1],[0,-1,0],[1,0,0]], symmetric real unitary and determinant1. fullM u=1⊗pairM u, hence localPair x=spinJ⊗fullM x is constant. Thus Cfield(v) is the SAME constant site-block matrix C0 for every field v. Phase.Design.bow=Cfield(grain...) and Phase.Bridges.pair=bow at row0, so
    pair m B U z = C0
exactly for ALL U,z; the auxiliary grain, paint and cue variables drop from the pair matrix, not from the scalar cue law. Theorem holds even if the cue weight depends very strongly on U,z.

C0 is real skew unitary, C0²=−I. The actual Slow.hop_mult with constant localPair implies hop C0=C0 cc(hop) for all actual two-hop links and real seam signs. Lift to shift via real site permutation. Slow.inter_spin and Cliff.spinJ_inter/spinJ_grading give the same intertwining for actual gamma/chirality. The actual Wilson operator A=wiel(U) (Frame and Operator/Gap) is a real-coefficient polynomial of these shifts, adjoints, gamma and grading; the intertwining survives adjoints because C0 unitary. Thus
    A C0=C0 cc A,   P C0=C0 cc P
for P=positive spectral projector on each admitted chart. As a consequence stage(P,C0)=C0 exactly; occupied and empty restrictions are quaternionic unitary pair forms. Filled(P,C0) has norm1 in the paired frame (actual Fock Pfaffian orientation); reserve=C0^-1 P, driftB=0, weldB=(1−P)C0 cc(1−P). The residual sheet has only pure same-type false-false and true-true excitation terms in the actual ribbon, not a mixed opposite-type block.

## 2. Actual cue integral does not cancel the finite filter

At fixed admitted coarse U, Ave/Silk.retire is silt(t,wiel(U),pair(U,z)), hence is the SAME quadratic R_t(U) for every cue z by Section1. Pastry/Pie.Quilt.mast gives zero body. Maize/Peak.chillT is exactly hollow(fund(U,z)−cabinQ(U,z))+R_t(U), so
    exp(chillT)=exp(fund−cabinQ) · exp(R_t(U)).
The actual Petal.Cabin.motor uses seat-weighted integrand; Ave/Tower.travel sets seat U=rock m B U.val with the true law. Gully/Fibre.deltaQ's proof explicitly writes the same integrand M(z)=law(U,z) • exp(chillT(U,z)) under rains m. Thus no change in cue measure, weights, support, order or normalization is made:
    motor(travel,exp chillT)(U)=A(U)exp(R_t(U)),
    A(U)=∫ law(U,z) exp(fund(U,z)−cabinQ(U,z)) dz.
Bochner factoring a fixed vector is exact, including zeros of individual law factors. Where actual Gully/Depth.nozz supplies exp(Y(U)) equality, the full integrability is guaranteed because undefined integral is zero but exp Y invertible (this exact argument is in Fibre.deltaQ). Taking pane/body gives A(U)=exp(pane Y(U))≠0. Normalize by that scalar and use finite nilpotent log in the actual even creation algebra:
    Y(U)−hollow(pane Y(U)) = R_t(U)                         (1)
EXACTLY. Scalar logarithm branch is irrelevant. All possible cue dependence/scalar cancellation remains within the true scalar A; no independently normalized law or positivity premise.

The author dfd6453 Gully.Cove lit_ins W,V satisfy V−W=Marsh(Y−body Y)=Marsh(R_t(U)), because their other CordQ terms are scalar and the actual generator permutation Marsh preserves body. Thus the full omitted source is exactly the actual finite filter quadratic, not arbitrary high-order fermionic remainder. It is genuinely pure charge ±2 under the native Boolean quarter. Actual finite filtered ket not a quarter eigenstate (vacuum degree0 and degree2 nonzero, quant grow invertible and degree preserving); after cue integration the same fixed ket multiplied by a nonzero scalar, so cue integration cannot restore its quarter eigenphase. Gauge integration is a separate question.

## 3. Exact all-source filtered overlap matrix

Use true paired exterior orientation of occupied_words Dec24 (1)–(5); the original adjoint color pairing above can be relabeled by its fixed unitary symmetric-pairing frame to real color coordinates. This is only a constant basis change, transporting both Pfaffian and ordered sources, not changing gauge law. Write J=C0 in this convention and charge form C=-J Γ. The actual centered map Φ is linear on arbitrary ket with the exact native bra relabel and field contact, as in previous donor 2cd16796.

Diagonalize the actual Hermitian A in complete symplectic paired eigenvectors (u_i,-J conjugate u_i) with eigenvalues λ_i on each pair. The Pfaffian orientation of every occupied pair subset is fixed by this SAME J. Hence exactly
    pairWave(J)=Σ_{I subset pairs} Ψ_I,
    quant(grow(A,t))pairWave(J)=Σ_I (Π_{i∈I} q_i) Ψ_I,
    q_i=e^{2t λ_i}.
Ψ_I is the true wedge of occupied paired subset; no auxiliary probability law. For each I the exact occupied_words identity (2) applies to the paired projector Π_I irrespective of whether it is the physical spectral sign projector: its original proof uses only two paired projections and their principal-angle decomposition. It gives the raw ordered source Gaussian with D_I=P_+ Π_I+P_-(1−Π_I), including all ranks and zeros. The universal contact exp(ηᵀC^-1η/2) is the same for each ket and is retained once by the linear source map.

Write D_I=P_-+Γ Σ_{i∈I}Π_i. In the Grassmann exponent, the added terms ω_i=λfieldᵀ C Γ Π_i λfield/2 are even commuting skew rank-two 2-forms, so ω_i²=0. The following finite identity holds coefficientwise, including all sources:
    Σ_I (Π_{i∈I} q_i) exp(base+Σ_{i∈I}ω_i+ηᵀλfield)
      = Π_i(1+q_i) exp(base+Σ_i [q_i/(1+q_i)]ω_i+ηᵀλfield).
Indeed each pair factor 1+q_i exp ω_i=(1+q_i)exp([q_i/(1+q_i)]ω_i). No inverse of D, all λ_i finite. Hence the actual finite filtered source equals the Pfaffian Gaussian with
    P_t=(I+exp(-2t A))^-1,
    D_t=P_+P_t+P_-(1−P_t)=(I+Γ tanh(t A))/2,               (2)
times exact scalar Π_pair(1+e^{2t λ_i}), in the same original measure orientation and with same cue/gauge scalar. After the actual exp(t energ) leading occupied normalization t tr(AP), residual scalar is Π_pair(1+e^-2t|λ_i|). The source identity is EXACT at finite t, not a small correction or inverse-matrix analogy. It is on fixed gauge fiber; global normalized comparison still depends on actual gauge history and scalar.

At trivial gauge, A(p)=Γ[b(p)+i γ·sin p], E=√(b²+sin²). Since tanh(tA)=tanh(tE)A/E,
    D_t(p)=½[1+(tanh(tE)/E)(b+iγ·sin p)].
At p=0 of the continuous symbol b=−1,E=1, so D_t(0)=1/(1+e^{2t}) times identity. Under physical AP boundary p=0 is not an actual finite mode, but near p smallest this is an explicit relevant infrared mass floor in the free symbol. Kinetic slope tanh(t)/2. In physical lattice units m≈(2/tanh t)/(1+e^{2t})·a^-1. With t=radiusB x~log²x and physical a exponential in reference gauge inverse-coupling x, m does not vanish; it grows relative to fixed physical momentum. This is the actual native unintegrated, cue-integrated fixed-gauge free effect, not the earlier illustrative paired block. Gauge field integration/fit does not automatically cancel or retune it.

## 4. Exact occupied source replacement matching the scalarized W

There is a clean mathematically compatible alternative UV input if the author's intended original physical theory is the EXACT occupied overlap, not the finite logistic-filtered theory. Define the projected physical ratio input by replacing
    quant(grow A t) pairWave(C0)
with its exact filled projection
    exp(t tr(AP)) filled(P,C0)
inside the very same original ratioRF amplitude and cutoff, retaining law(U,z), exp(−cabinQ), all guard indicators, Haar/cue integrals and every actual exterior test. This is a CHANGE OF INPUT from finite-filter source to exact occupied source and must be stated, not silently asserted equal to old ratioRF. The original Phase/BaseState.afield identifies filled(P,C0)=exp(fund) sound(U); hence the new source conditional cue integral is exactly A(U) exp(t energ) times the same occupied reference source. By Section2 and Gully/Fibre.deltaQ/chord_D, this is just the proof of chord_D with R_t removed, i.e.
    motor of exp(hollow(fund−cabinQ)) = exp(hollow(pane Y)),
and the unchanged CordQ candle/energ and Marsh give EXACT setD(W) for this new projected integral. The actual source residual vanishes by definition of the exact occupied input, while its scalar weight is the one already present in the author's projected trajectory. No independently chosen gauge law or new UV couple is invented: same scalar and physical occupied rank, but finite filter has been replaced by exact projection.

Consequently an author-compatible source patch can retain dfd6453 neutral scalar W and restore a Diet-type eyes/lit_R identity for the NEW projected ratio input with the original guard proof. Do not write old eyes equating W to the OLD finite-filter V integral; it is false pointwise for general exterior tests. This replacement is a genuine massless overlap occupied-source representation at the native starting gauge law, and algebraic neutrality then follows from actual rank phase as previously. It does not prove the old finite-filter normalized continuum limit equals the projected one, nor identify the native deterministic gauge/block history with the separate UV20 noisy odd trajectory, nor prove complete later physical fitted returns. Those exact model-choice/trajectory glue steps remain. A corrected proof can choose exact occupied input from the start if that is the stated physical target, or prove a separate admissible filter-time/mass scaling adjustment with actual trajectory.
