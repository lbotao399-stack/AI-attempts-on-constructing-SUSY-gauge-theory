# Exact native auxiliary time, additive mass, phase and fixed vacuum scalar for the doubled target

This resolves the numerical boundary between the ORIGINAL finite occupied comparison ket and the ACTUAL native auxiliary in #2684/#2695, not the interacting trajectory estimate. Sources: original Words blob 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (2),(3),(4), Gram heat blob 811a954f (1), Gram plane c278ff8605df25b6f17d1f8dacf7f1de356e0ef6 (1); actual target finite CAR/Berezin whole-source adapter source packet118; native `Statements/AuxiliaryTwist.lean`, `Twisted/HaarTwist.lean`, `Twisted/Positive.lean` at #2684 immutable 846179abb2b7fc1c16a5f6501e62b59734e078f7; `Statements/ComparedWords.lean` blob 42ee56793250181f92f5996a843c577a1f82ad9a at 6118cf28a6054a8d1646e80c71476ed0ef9b5a91. The latter states native u=2s and additive M=m/(1−m) as the actual comparison choices, but is a source contract, not a proof; the scalar below must additionally be registered in AuxNumbers.

## 1. Finite all-rank heat polynomial by quaternionic pair expansion

At fixed actual retained gauge V=fermionLinks(U) in either A or P, let H be the Hermitian Wilson matrix in the original paired convention (transported to native by the actual constant adapter), Γ chirality and C=−J_spin Γ. Let d_f=12 N⁴ be the complete one-particle dimension. H is quaternionic real and Tr H=0, the latter from its Wilson spin blocks, with either real sector seam. Choose an orthonormal paired eigenbasis indexed by j=1,…,d_f/2, eigenvalue λ_j repeated twice; let P_j be the paired rank-two orthogonal projection. The fixed onsite paired state Pcal expands over subsets S of pairs. Exactly as Words §1 specifies, the coefficient on each occupied paired line is one in its canonical paired order (permuting whole pairs is even); hence
  Γ₂(e^{sH})Pcal = Σ_S (∏_{j∈S} e^{2sλ_j}) Ψ_{P_S},  P_S=Σ_{j∈S}P_j.
Here Γ₂ means exterior second quantization, not chirality. This holds for any H real Hermitian paired, including zero eigenvalues, no sign/inverse/gap needed.

For each P_S the full Words (2) identity applies exactly, with D_S=P_+ P_S+P_−(1−P_S)=P_−+ΓP_S. Words (4) with constant original centered mass m and |m|<1 applies likewise to every pair occupation, even unmatched ranks:
  e^{η^T C^-1 η/2} Φ(e^{mB} Ψ_{P_S};sqrt(1−m)η)
    = ∫ dλ exp(½ λ^T C[m+(1−m)D_S] λ + η^Tλ),
  B=−X^T C X/2.
Its phase is in the original field/source convention; the raw mass exponential is the literal one on the LEFT of the heat ket (no new componentwise pair coefficient). The finite identity does not require positivity on any pair occupation or no accidental zeros.

Write t_j=e^{2sλ_j}>0, A_j=(1−m) λ^T C Γ P_j λ /2. Because CΓ=−J_spin and P_j is the real paired rank-two projection, CΓP_j is skew of rank two (J_spin P_j=P_j^T J_spin), so the Grassmann 2-form A_j is decomposable and A_j²=0. All A_j have even parity and commute. Therefore summing the full polynomial BEFORE Berezin integration:
  Σ_S (∏_{j∈S}t_j) exp(Σ_{j∈S} A_j)
   = ∏_j (1+t_j e^{A_j})
   = ∏_j(1+t_j) exp(Σ_j [t_j/(1+t_j)] A_j).
This is exact even at degeneracies and arbitrary odd source η. Consequently
  e^{η C^-1η/2} Φ(e^{mB} Γ₂(e^{sH})Pcal;sqrt(1−m)η)
   = C_s(H) ∫ dλ exp(½ λ^TC[m+(1−m)D_s]λ+η^Tλ),
  D_s=P_-+Γ (1+e^{-2sH})^-1 = (1+Γ tanh(sH))/2,
  C_s(H)=∏_j(1+t_j)=2^{d_f/2} exp(½ Tr log cosh(sH)).
In the scalar, ∏ e^{sλ_j}=exp(s Tr H/2)=1. These equations are polynomial equalities in η for every actual retained field, and the fixed gauge-independent phase is the same phase as the original Words identity. The native target adapter identifies the normalized vacuum at D=1 with 1 (the original Ω_+ paired line and native division by massIntegral); the constant conjugation/phase is not chosen per H or rank.

## 2. Additive native mass, true whole-source contact, native AuxNumbers scalar

At m real with |m|<1, let M=m/(1−m) and change odd variables λ'=sqrt(1−m)λ. The Jacobian for Berezin integration is dλ=(1−m)^{d_f/2}dλ', and
   m+(1−m)D_s=(1−m)(D_s+M I).
The native `auxOperator` is exactly D_s+M I when its heat parameter u=2s; native `auxWeight` is exp(½ Re Tr log cosh(uH/2)), which equals C_s(H)/2^{d_f/2} at real H. Thus after the one fixed target normalized CAR/Berezin adapter, at zero source and at each actual V,
  ⟨Ω_+, e^{mB} Γ₂(e^{sH})Pcal⟩
    = [2(1−m)]^{d_f/2} × [native auxWeight(2s,V) × native Berezin Gaussian(D_s+M)/massIntegral(N)].
In P the same equation uses periodic Hermitian Wilson and the same massIntegral(N). No gauge-dependent factor, fixed-sector orientation or Pf division: the factor [2(1−m)]^{d_f/2} is real positive, independent of gauge and same for the two sectors at their common auxiliary m. The true microscopic fine gauge law β_tilde,c remains identical on both sides. This also passes through integration of the actual hidden fine gauge variables, without changing the physical retained state or regulator.

For completeness write Z_s,M(ξ) for the additive (unweighted) Gaussian source polynomial in the ORIGINAL source convention. In the previous formula set ζ=sqrt(1−m)η and use the odd-variable scaling. The raw-contact reconstruction has the exact expression
  e^{ζ C^-1ζ/2} Φ(e^{mB} Γ₂(e^{sH})Pcal;ζ)
   = C_s(H)(1−m)^{d_f/2}
     exp(−m ζ^T C^-1ζ/[2(1−m)]) Z_s,M(ζ/(1−m)).
Thus the raw whole-word auxiliary insertion uses a local mass contact kernel −M C^-1 in this source convention and dilation 1/(1−m), with the original full ordered complementary-coefficient/field phase map. For the CENTERED source Φ instead omit the left contact exponential; its contraction kernel is then −C^-1/(1−m), not the mass-only contact. In either case the numerical scalar contact of a pair belongs INSIDE the particular whole-word observable W; no identity field-label is fabricated. The native source phase and ordered raw word are related by the same fixed complete target adapter, not by applying a separate phase to each Wick term. This proves the finite whole-source map, not the physical averaging/half-support/lower-bound requirements of `ComparedWords`.

At cutoff N let the actual original Fock auxiliary fit be (tilde beta_raw,s,m,tilde W_Fock), where tilde W_Fock is its one complete extracted scalar (hard gauge, actual heat flat scalar s Tr|H_flat|/2, later scalar ledger). The actual native data for both A/P in `Energy.AuxNumbers` are therefore
    b = tilde beta_raw,
    heat = 2s,
    mass = m/(1−m),
    scalar = tilde W_Fock − (d_f/2) log[2(1−m)].
Here m=v_N/h² is original fitted centered coefficient, small by its actual trajectory disk, not the physical sea mass (zero). This scalar sign follows exactly from e^{-tilde W_Fock} Z_Fock=e^{-[tilde W_Fock−log factor]} Z_native. The hard and later scalar are not re-extracted or divided again. In the P normalization use the SAME A auxiliary scalar; its actual P ledger deficit is unchanged by this common conversion at fixed auxiliary m. At m=0,s=0 the original paired line vacuum is 1, the native ratio is 2^{-d_f/2}, which verifies the necessary 2^{d_f/2} factor directly. Both physical normalized partition and auxiliary use the same native massIntegral orientation. An ambiguous equality of original time s to native u, or omission of this volume scalar, would produce the wrong physical finite normalization.

## 3. Actual doubled sewing does not require positive type of the fresh regulator

The older single-grid Gram target explicitly needs positive character expansion for plaquettes cut by a LINK-plane. This is NOT the actual doubled-grid #2684 proof. Read native `Twisted/HaarTwist.lean`: it splits fine sites/links into actual two half domains and shared boundary G, uses measure-preserving `reflectHalf`, the complete `combined_merge` identity with boundary `flipBoundary`, then `W0_nonneg β c hc.nonneg G` times the actual spin Gram on doubled Boolean sample labels. The assumptions on c enter exact reflected half-factorization, continuity/boundedness and nonnegative shared boundary weight. The A/P comparison follows from adding the Haar boundary translate and ±1 coefficient signs; there is NO use of a Fourier/character positive-type expansion. `Twisted/Compose.lean` proves that boundary flipped links do not occur at the actual odd retained fermionLinks, and iterates four signs; `Twisted/Positive.lean` concludes `auxiliaryTwist : AuxiliaryTwist`. This is an inequality of actual normalized REAL partition reads |auxiliaryP|≤auxiliaryA with massIntegral; not microscopic physical positivity, and no sign of β or comparison M required beyond finite theorem assumptions.

The fresh physical direct trace regulator c_R is legitimate for this actual theorem on the same law. Its smooth trace factor, c_R≥0, c_R(1)>0, and strict support chord bound are exactly the four fields of native IsCutoff, supplied by the explicit math/native candidate ActualDoubledTargetTraceCutoff.lean using fresh R=2000 (or stronger fixed R chosen before charts), with operator chord square=2−Re Tr(g). Its interior collar log Taylor and physical cap used in previous doubled hard marginal remain unchanged. No Fourier positive type of c_R is asserted, and no substitution by old convolution-square law is necessary. Source math is independent of whether the #2684 hosted replay/merge has completed; no native build performed in this note.

### Exact native pins and normalization caveat
The frozen Paper.Target blob 967fa99dc901bf0d66349b641fde1156cf62364c lines 31–35 literally gives IsCutoff fields smooth, nonneg, one, small≤1/1000; our strict chord<1/2000 suffices. Native Statements/Auxiliary.lean at #2684 explicitly says no plaquette crosses the doubled reflection planes and no positive type of c is needed. Its auxOperator/auxWeight definitions use the actual retained H and tanh(u*h/2), cosh(u*h/2). Native Twisted/Compose.lean `signedIntegrand_mass` proves `signedIntegrand 0 (1/2) s U = massIntegral N` by `signedOperator 0 (1/2) ... = 1` and zero log-cosh, with `mass_ne` available there. This verifies the native unit Gaussian normalization at D=1 without assuming a sign for massIntegral or using a gauge Pfaffian denominator. The target adapter phase i maps C_target=−C_original under the full source substitution as previously established; d_f is the cardinal of retained Component N, not the doubled gauge grid. Tr H=0 uses the exact spin contractions Tr Γ=Tr(Γγ_μ)=0 multiplying spin-blind Wilson/site/color shifts, independent of the seam. Hermitian P_j commutation with the paired antiunitary implies P_j J=J P_j^T and, since J²=−I, also J P_j=P_j^T J; hence the skew rank-two identity holds even for an arbitrary chosen paired basis in a degenerate eigenspace. The displayed scalar conversion is applied exactly ONCE, from an ORIGINAL Fock-normalized ledger; if a target-specific scalar has already included this conversion, it is not subtracted again.

## Independent peer — B7
FINAL NARROW ACCEPT §§1–3, including actual immutable native HaarTwist shared boundary W0 nonnegative via hc.nonneg (not character expansion), Statements/Auxiliary explicitly no positive type, and Twisted/Positive exact finite auxiliary inequality. Pair expansion, Berezin Jacobian, correct original raw/centered contacts, native time/mass and one scalar sign checked. Same physical gauge law and common A auxiliary scalar for P; apply no duplicate factor if already in native units. No fitted trajectory or native replay asserted.
