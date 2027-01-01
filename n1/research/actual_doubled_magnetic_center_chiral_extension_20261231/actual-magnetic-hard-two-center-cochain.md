# Actual doubled regulator magnetic P: hard-two seam identity, signed plaquette cutoff, same Haar fiber and exact raw trace insertion

Independent source proof, 31 Dec. This addresses one concrete missing precone bridge highlighted in Step14/19 author audit, not a claim of full target e=0. Physical target definitions pinned review-current-target/Paper/Functional.lean::fineSite, fermionLinks, gaugeMeasure and Target.lean::IsCutoff, wilsonWeight, latticeIntegral. Exact original precone Vac energy zero source overlap_vacuum_energy_zero_dec26.md §1 A/P, Lifts, Charge, Lemma1; original Trace(10),(11). The physical regulator is the target with fine gauge lattice 2N and MID fermion lattice N, actual chosen common beta(δ), cutoff c fixed, no hard noise. Original same-grid P compares AP spin and periodic adjoint spin with two anticommuting twists. Do not use mass-residual D01.2 as this massless law.

## 1. Covering-lattice source and exact hard seam equation
Use integer coordinates on fine and MID covers, reducing stored origins to [0,2N)^4 and [0,N)^4 respectively. Let Ω_1=iσ_1, Ω_2=iσ_2, Ω_3=Ω_4=1 (old axes label; target relabel by fixed frame). Thus Ω_1Ω_2=−Ω_2Ω_1. For each μ let the fine link covering field satisfy
    U(z+2N e_μ,ν)=Ω_μ U(z,ν) Ω_μ^-1
and MID spin letters transform under Ad Ω_μ, with no extra spin minus in P. The conjugations commute exactly even though Ω_1,Ω_2 anticommute, so this gives a well-defined covering field from ordinary Haar fundamental-domain variables U. A uses Ω_μ=1 and all-axis AP spin. The physical plaquette on the cover is the positive oriented four-link product; its trace, r²=2−Re tr and cutoff are well-defined on the fine fundamental domain.

The literal hard image is
    V(x,μ)=U(2x+1,μ) U(2x+1+e_μ,μ).
It obeys V(x+N e_ν,μ)=Ω_ν V(x,μ) Ω_ν^-1 immediately by the two covering-link identities. This is the SAME physical fermionLinks, interpreted on the actual covering field, no independent repair. Importantly, write seam-crossing indicators
    s_f(z,μ)=1_{z_μ=2N−1}, s_m(x,μ)=1_{x_μ=N−1},
    A(z,μ)=U_stored(z,μ) Ω_μ^{s_f(z,μ)}
for a periodic representative of the twisted link (SU2, with a center correction below).
Write V_stored as above, reducing the second root modulo 2N and applying the required sheet conjugation. Then exactly
    A(firstLink N (x,μ)) A(secondLink N (x,μ))
       = V_stored(x,μ) Ω_μ^{s_m(x,μ)}.                       (H)
Proof by the two cases:
* x_μ<N−1: both physical stored fine links have no seam in direction μ; neither end crosses the fundamental domain; product A1A2=U1U2=V_stored.
* x_μ=N−1: first link begins at 2N−1 and crosses to 2N; its periodic representative is U1Ω_μ. The second begins at even 0 modulo 2N and is NOT a crossing link. Its cover value is Ω_μ U2 Ω_μ^-1, so V_stored=U1Ω_μ U2 Ω_μ^-1 and A1A2=U1Ω_μ U2=V_stored Ω_μ.
Other coordinates fixed at odd roots and never cross during this path. Negative hard orientation uses inverse of this exact path at predecessor, no second seam. Thus after applying Ad, the actual MID overlap operator is precisely the original magnetic operator with the specified color seam matrices, including its one-plane magnetic index problem; the hard factor does not generate a new magnetic seam or additional AP sign. This equality is literal on every fine gauge draw, no small-field assumption.

## 2. Fine physical plaquette equals CENTER-SIGNED periodic representative, not naive plaquette
For a positive plaquette at stored z in axes μ<ν, put a=s_f(z,μ), b=s_f(z,ν) (0/1). Abbreviate the four stored link variables in order U_1=U_μ(z), U_2=U_ν(z+μ reduced), U_3=U_μ(z+ν reduced), U_4=U_ν(z). The physical COVER plaquette uses the conjugations on the two shifted origins:
    P_cov=U_1 Ω_μ^a U_2 Ω_μ^{-a} Ω_ν^b U_3^-1 Ω_ν^{-b} U_4^-1.
The periodic representative A plaquette is instead
    P_rep=U_1 Ω_μ^a U_2 Ω_ν^b Ω_μ^{-a} U_3^-1 Ω_ν^{-b} U_4^-1.
Hence P_cov=ε(z,μ,ν) P_rep with ε=−1 precisely if a=b=1 and {μ,ν}={1,2}, otherwise +1. In other words the center two-cochain lives on the corner plaquettes in the one twisted plane, period b_12=1 only. Same statement for MID after (H), with N in place of 2N. The adjoint link plaquette of the corresponding periodic representative is Ad(P_cov)=Ad(P_rep), as it must be, but the gauge action/cutoff MUST read the signed SU2 plaquette ε P_rep. For example flat U_stored=1 gives P_cov=1 even at twisted corner, whereas P_rep=−1 there. Using naive Paper.wilsonWeight on periodic representative A would kill this flat magnetic background. Correct magnetic weight is the original Paper.wilsonWeight local formula applied to these actual COVER values, or equivalently to ε times periodic A plaquette. The profile and actual fine seed roster must also read r(P_cov), not r(P_rep). This is a necessary physical equality for genuine P hNum, not just an abstract bundle remark.

This can be implemented in a small finite native algebra module without heavy overlap imports: prove the above ordered group word with explicit a,b cases and Ω_1Ω_2=−Ω_2Ω_1, central -1; the nontrivial case uses Ω_1^-1 Ω_2=−Ω_2 Ω_1^-1, obtained from the anticommutation by left/right multiplying inverses. Then multiplication by all other links carries the central sign through. Need actual physical index seam indicators and firstLink/secondLink wrap in (H), not a new arbitrary cochain. The exact existing actual hardCellSite_parent and signed routeStoredLinks APIs supply finite geometry. Native replay still separate.

## 3. Exact same Haar split for twisted first step, and local lift reindex
The map stored U→A in §1 is product of fixed right translations by Ω_μ on crossing fine links, measure-preserving for normalized Haar. In particular the twisted physical law still uses exactly the original product measure over all actual fine stored links. With R the actual complementary stored links excluding designated second fine links, at fixed R,
    V(x,μ)=U1 Ω_μ^{s_m} U2 Ω_μ^{-s_m}
is a left and right Haar translation in its unique designated second link U2. Because those second links are distinct and not in R, the full joint map U↔(R,V) preserves product Haar exactly as the old ActualHardTwoHaar proof; the inverse is U2=Ω_μ^{-s_m} U1^-1 V Ω_μ^{s_m}. Alternatively perform old restore on periodic A and then undo the fixed MID right translations in (H). Exact same complement cardinality, no new link law, no twist weight or Jacobian. Then insert the one normalized ordinary predictor/repair conditional law on the ACTUAL twisted MID field V, with its real sampled frame/connector tags, using same normalized kernel as locally in A. There is still no independent hard noise.

For any complete physical read geometry that admits one nonwinding lift (including hard expanded stored paths and all actual negative tests), the cover field/local coordinates remove all seams. A and P local Haar variables are then related by fixed sheet conjugations, and spin by its seam signs/color Ad basis. The true oriented hard derivative A_1+Ad(U_1) A_2 is equivariant across this lift; the two actual field masks and correct fine plaquette/chord match after sheet change. The corrected same-X P0 and S must be formed from SAME compatible lifted field, P1 incoming from actual fine repaired Ustar then Q_h; their ordering/covariance is unchanged. If using already established local gauge-covariant frame/repair/tag rule, its conditional local law transforms by Haar. This proves local exact identity of the primitive physical inputs for nonwinding actual complete read geometry; it does NOT by itself bound terms winding or establish a full common A/P coefficient comparison. Those require the actual weak chart and full corrected path/owner source with support. Original Vacuum Lemma1 propagation uses only true winding reads and genuine same fitted A array; keep this distinction.

## 4. Exactly centered physical fine Wilson derivative and ratio (no P division)
At every finite N, take the SAME actual real parameter δ↦β_bare(δ), with fixed smooth cutoff c (chosen convolution) and all fixed bare field coefficients. Define physical energy
    S^A_N(U)=Σ_{positive physical fine plaquettes p}(1−(1/2)Re tr P_A(p)),
    S^P_N(U)=Σ_p(1−(1/2)Re tr P_cov(p)).
In periodic reps P_cov=εP_rep from §2. There are n_p=6(2N)^4 plaquettes for each. The exact raw normalized gauge weights after factoring common constants are
    w^s_β(U)=exp(−β S^s_N(U)) ∏_p c(P_s(p))/c(1),  s=A,P.
Original weights equal e^{β n_p}c(1)^{n_p} w^s_β. The microscopic ξ field operator/undivided Pf at massless is independent of β (cut and seams fixed). Let Z_s(β;F) be the literal undivided integral with these weights and source F. On finite compact gauge space, the support c admits same uniform bound of the actual gluino operator in each seam law (the full theorem of magnetic index/positivity still needed separately); every fixed bare polynomial source is integrable, and β derivative dominated by constant·n_p·exp(Cn_p) on fixed compact β interval. Thus
    ∂δ Z_s(β;F)=−β'(δ) Z_s(β;S^s_N F)
when F is held numerically fixed. One can use entire exponential finite integral and differentiation under integral; no derivative of the possibly Borel repaired representation or fitted coefficient. The same derivative formula for original unnormalized weights has the added β' n_p Z_s, identical A and P. Let Ω_A(F)=Z_A(F)/Z_A(1), r=Z_P(1)/Z_A(1), w_P(F)=Z_P(F)/Z_A(1), with Z_A(1)>0 in common orientation. Then exactly
    ∂δ r=−β'(δ)[w_P(S^P_N)−r Ω_A(S^A_N)].                 (D)
This does not require Z_P(1)>0 or its logarithm. At P zeros it remains valid. The common scalar compensation exp(−u_A) also cancels in r even if u_A differentiates and includes β-dependent chart constants; do not instead divide P by its own separately fitted u_P. If analytic effective reentry uses a different P scalar internal decomposition, its exact restored difference must precede (D). ζ=β_bare+2κ_corr and fixed cutoff implies ζ'=β_bare', so same trace derivative after cutoff splitting.

The actual local bare plaquette mark at a physical fine vertex y is one quarter of each incident positive plaquette, times its true chord energy. More explicitly S_N(g)=(1/4)Σ_p(1−(1/2)Re tr P_s(p))Σ_{v corner p}g(v). At g=1 recovers S_N with no extra power or root duplication. Keeping local root p and actual support before projecting through compound parent permits the genuine normalized short neutral reading. The site density is physical fine, but the final reference normalized θ,Y reading uses actual first compound coefficients and MID/output normalization. Do not insert an extra 16 into (D), nor replace S^P by bare unsiged periodic A plaquette. This is the literal target counterpart of original Vacuum Eq(14)/Trace Eq(10), proven here at raw finite level.

## 5. Exact remaining bridge
Given (H), signed gauge profiles and Haar identity, the target magnetic law is now an actual single doubled physical regulator (A/P only seam changes) for the raw action insertion. To finish the original precone selection, still need: (i) physical target twisted case admissibility/index/positive orientation and true magnetic auxiliary heat inequality/removal with same corrected A fit and own compensated scalars; (ii) complete corrected A/P nonwinding comparison on the actual selected marked histories, winding estimate and common lower pressure; (iii) actual neutral short reading of THIS physical fine S_N(g) into target θ,Y and residual Q with same current normalizations, plus β running on same complex interval; (iv) fixed-cell normalized marked sign/calibration. Then original (D)→trace response→ratio recurrence→bounded deficit e=0 applies. No independent target e=0, same-grid numerical matrix identity or arbitrary nonwinding covariance claimed here. This is a concrete missing finite physical certificate, not a generic continuity wrapper.


Peer clarification (U10 NARROW ACCEPT §§1–4): for actual stored common left Lie coordinates u1,u2 in a crossing hard path, the true derivative is u1+Ad(U1 Ω_μ^s)u2, not u1+Ad(U1)u2. The latter is correct only after the second coordinate has already been lifted to Ω_μ^s u2 Ω_μ^-s. In the periodic representative A1, left derivative is unchanged by fixed right multiplication, and the existing hard tangent formula u1+Ad(A1)u2 gives the true source directly. This same signed coordinate must feed the actual compound Rows/Windows and owner masks. Do not apply conjugation twice. This confirms local source normalization even across the seam.


## 6. Small exact lexical native candidate for nontrivial magnetic center-corner and hard crossing
Source-only, independent of heavy Paper imports. Paper.Step01.pauli literal first two matrices are [[0,1],[1,0]] and [[0,-i],[i,0]], so the actual chosen twists i times these give exactly the definitions below. Their inverses are -Omega; this is the physical one-plane choice in original Vacuum Eq(1). This proves the exact nontrivial matrix word used in §§1–2, not full actual Paper.Lattice geometry. Native final client substitutes actual stored link matrices and verifies seam booleans using firstLink odd/even geometry. No claim of replay.

```lean
import Mathlib
open Matrix Complex
open scoped Matrix

noncomputable section
namespace ActualMagneticHardTwoLite

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

-- Exact lexical matrices i * Paper.pauli 0 and i * Paper.pauli 1.
def Ω₁ : M := !![0,I; I,0]
def Ω₂ : M := !![0,1; -1,0]

theorem omegaOneInv : (-Ω₁)*Ω₁=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Ω₁,Matrix.mul_apply,Fin.sum_univ_two,I_mul_I]

theorem omegaTwoInv : (-Ω₂)*Ω₂=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Ω₂,Matrix.mul_apply,Fin.sum_univ_two]

theorem exactInverseSeamCross : (-Ω₁)*Ω₂=-(Ω₂*(-Ω₁)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Ω₁,Ω₂,Matrix.mul_apply,Fin.sum_univ_two]

/-- Literal one-plane doubly-seam-crossing SU2 plaquette word:
the two inverse/forward twists are interchanged once, not projected
to adjoint before applying the fundamental trace. -/
theorem actualMagneticCorner (u1 u2 u3inv u4inv : M) :
    u1*Ω₁*u2*(-Ω₁)*Ω₂*u3inv*(-Ω₂)*u4inv =
      -(u1*Ω₁*u2*Ω₂*(-Ω₁)*u3inv*(-Ω₂)*u4inv) := by
  calc
    _ = (u1*Ω₁*u2)*((-Ω₁)*Ω₂)*(u3inv*(-Ω₂)*u4inv) := by
      noncomm_ring
    _ = (u1*Ω₁*u2)*(-(Ω₂*(-Ω₁)))*(u3inv*(-Ω₂)*u4inv) := by
      rw [exactInverseSeamCross]
    _ = _ := by noncomm_ring

/-- Literal hard path with one seam on the odd-start first link.
u₂ is in the fundamental stored chart; its lifted value is Ω u₂ Ωi.
The MID periodic representative equals product of periodic fine links. -/
theorem actualMagneticHardCross (u1 u2 Ω Ωi : M) (h : Ωi*Ω=1) :
    (u1*Ω*u2*Ωi)*Ω=(u1*Ω)*u2 := by
  calc
    _ = (u1*Ω*u2)*(Ωi*Ω) := by noncomm_ring
    _ = _ := by rw [h,mul_one]

/-- The literal lifted input differential in stored link coordinates. -/
theorem actualMagneticHardCrossTangent (u1 u2 Ω Ωi a1 a2 : M)
    (h : Ωi*Ω=1) :
    (a1*u1*Ω*u2*Ωi+u1*Ω*a2*u2*Ωi)*Ω=
      a1*(u1*Ω*u2)+(u1*Ω)*a2*u2 := by
  calc
    _ = (a1*u1*Ω*u2+u1*Ω*a2*u2)*(Ωi*Ω) := by noncomm_ring
    _ = _ := by rw [h,mul_one]; noncomm_ring

end ActualMagneticHardTwoLite
#print axioms ActualMagneticHardTwoLite.omegaOneInv
#print axioms ActualMagneticHardTwoLite.omegaTwoInv
#print axioms ActualMagneticHardTwoLite.exactInverseSeamCross
#print axioms ActualMagneticHardTwoLite.actualMagneticCorner
#print axioms ActualMagneticHardTwoLite.actualMagneticHardCross
#print axioms ActualMagneticHardTwoLite.actualMagneticHardCrossTangent
```

The nontrivial theorem actualMagneticCorner directly uses the actual fixed Omega matrices; other seam cases have identity twist on one crossing factor and no commutator, and axes 3,4 identity gauge seam. Formal final carrier registration must still prove actual fine plaquette periodic representative map and crossing cases, then use this lemma in literal physical cutoff/energy evaluator. Actual center hNum support and native joint Haar remain separate. This is a bounded exact candidate suitable for one spare strict Mathlib-only slot, not another arbitrary group model.
