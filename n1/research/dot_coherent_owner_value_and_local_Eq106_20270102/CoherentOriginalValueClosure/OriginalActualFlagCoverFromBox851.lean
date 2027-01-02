import OriginalActualFlagWitnessShare851
import OriginalActualAffectedCoarseBoxPrice851
import Mathlib.Tactic

/-! Actual output flag witness cover from the literal coarse chord
test and primary (10.5) Box upper bound. A very-large coarse face must
have at least one true very-large fine or noise input. No independent
assumed flag count or threshold replacement. -/
namespace XuGap.ActualFlagCoverFromBox851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualNativeOwnerSeedCount851 ActualVeryLargeSeedPrice851
 ActualAffectedCoarseBoxPrice851 ActualFlagWitnessShare851
open scoped BigOperators
noncomputable section
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]{n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] in
theorem actualLargeCoarseInput (q:C)(box:C→Finset F)(bd:C→Finset B)(k T δ:ℝ)
    (hk:0≤k)(_hT:0≤T)
    (hBox:chord (X.coarseGroup q)≤(∑ p∈box q,k*chord (X.fineGroup p))+(∑ b∈bd q,chord (X.noiseGroup b)))
    (hsmall:k*T*((box q).card:ℝ)+T*((bd q).card:ℝ)≤δ)
    (hLarge:δ<chord (X.coarseGroup q)):
    (∃ p∈box q,T<chord (X.fineGroup p))∨(∃ b∈bd q,T<chord (X.noiseGroup b)):=by
  classical
  by_contra h
  push Not at h
  have hf:(∑ p∈box q,k*chord (X.fineGroup p))≤k*T*((box q).card:ℝ):=by
    calc
      _≤∑ _p∈box q,k*T:=Finset.sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_left (h.1 p hp) hk)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hn:(∑ b∈bd q,chord (X.noiseGroup b))≤T*((bd q).card:ℝ):=by
    calc
      _≤∑ _b∈bd q,T:=Finset.sum_le_sum (fun b hb=>h.2 b hb)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  linarith only [hf,hn,hBox,hsmall,hLarge]

def actualFineFlagWitnesses (G:Finset Flag)(Ac:Finset C)(incident:C→Finset Flag)
    (box:C→Finset F)(p:F):Finset Flag:=
  G.filter (fun g=>∃ q∈Ac,p∈box q ∧ g∈incident q)

def actualNoiseFlagWitnesses (G:Finset Flag)(Ac:Finset C)(incident:C→Finset Flag)
    (bd:C→Finset B)(b:B):Finset Flag:=
  G.filter (fun g=>∃ q∈Ac,b∈bd q ∧ g∈incident q)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
theorem actualFlagCoverFromPhysicalBox (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(G:Finset Flag)
    (incident:C→Finset Flag)(box:C→Finset F)(bd:C→Finset B)(k T δ:ℝ)
    (hk:0≤k)(hT:0≤T)
    (hFlag:∀ g∈G,∃ q∈Ac,g∈incident q ∧ X.tc<chord (X.coarseGroup q))
    (hBox:∀ q∈Ac,chord (X.coarseGroup q)≤(∑ p∈box q,k*chord (X.fineGroup p))+(∑ b∈bd q,chord (X.noiseGroup b)))
    (hsmall:∀ q∈Ac,k*T*((box q).card:ℝ)+T*((bd q).card:ℝ)≤δ)
    (hOwnF:∀ q∈Ac,∀ p∈box q,T<chord (X.fineGroup p)→p∈Af)
    (hOwnB:∀ q∈Ac,∀ b∈bd q,T<chord (X.noiseGroup b)→b∈Ab):
    G⊆((mediumSet X Ac δ).biUnion incident)∪
      ((veryFine X Af T).biUnion (actualFineFlagWitnesses G Ac incident box))∪
      ((veryNoise X Ab T).biUnion (actualNoiseFlagWitnesses G Ac incident bd)):=by
  classical
  intro g hg
  obtain ⟨q,hq,hInc,hChord⟩:=hFlag g hg
  by_cases hs:chord (X.coarseGroup q)≤δ
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hChord,hs⟩,hInc⟩
  · obtain ⟨p,hp,hLarge⟩|⟨b,hb,hLarge⟩:=actualLargeCoarseInput X q box bd k T δ hk hT
      (hBox q hq) (hsmall q hq) (lt_of_not_ge hs)
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hOwnF q hq p hp hLarge,hLarge⟩,
        Finset.mem_filter.mpr ⟨hg,q,hq,hp,hInc⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_filter.mpr ⟨hOwnB q hq b hb hLarge,hLarge⟩,
        Finset.mem_filter.mpr ⟨hg,q,hq,hb,hInc⟩⟩

omit [Fintype F] [Fintype C] [DecidableEq C] in
theorem actualFineFlagWitnessCard (G:Finset Flag)(Ac:Finset C)(incident:C→Finset Flag)
    (box:C→Finset F)(p:F)(Kinc Kbox:ℕ)
    (hi:∀ q∈Ac,(incident q).card≤Kinc)
    (hBoxCount:((Ac.filter fun q=>p∈box q)).card≤Kbox):
    (actualFineFlagWitnesses G Ac incident box p).card≤Kinc*Kbox:=by
  classical
  let Q:=Ac.filter (fun q=>p∈box q)
  have hh:actualFineFlagWitnesses G Ac incident box p⊆Q.biUnion incident:=by
    intro g hg
    obtain ⟨q,hq,hp,hInc⟩:=(Finset.mem_filter.mp hg).2
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hp⟩,hInc⟩
  calc
    _≤(Q.biUnion incident).card:=Finset.card_le_card hh
    _≤∑ q∈Q,(incident q).card:=Finset.card_biUnion_le
    _≤∑ _q∈Q,Kinc:=Finset.sum_le_sum (fun q hq=>hi q (Finset.mem_filter.mp hq).1)
    _≤_:=by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]; exact (Nat.mul_le_mul_right Kinc hBoxCount).trans_eq (mul_comm _ _)

omit [Fintype B] [Fintype C] [DecidableEq C] in
theorem actualNoiseFlagWitnessCard (G:Finset Flag)(Ac:Finset C)(incident:C→Finset Flag)
    (bd:C→Finset B)(b:B)(Kinc Kbox:ℕ)
    (hi:∀ q∈Ac,(incident q).card≤Kinc)
    (hBoxCount:((Ac.filter fun q=>b∈bd q)).card≤Kbox):
    (actualNoiseFlagWitnesses G Ac incident bd b).card≤Kinc*Kbox:=by
  classical
  let Q:=Ac.filter (fun q=>b∈bd q)
  have hh:actualNoiseFlagWitnesses G Ac incident bd b⊆Q.biUnion incident:=by
    intro g hg
    obtain ⟨q,hq,hp,hInc⟩:=(Finset.mem_filter.mp hg).2
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hp⟩,hInc⟩
  calc
    _≤(Q.biUnion incident).card:=Finset.card_le_card hh
    _≤∑ q∈Q,(incident q).card:=Finset.card_biUnion_le
    _≤∑ _q∈Q,Kinc:=Finset.sum_le_sum (fun q hq=>hi q (Finset.mem_filter.mp hq).1)
    _≤_:=by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]; exact (Nat.mul_le_mul_right Kinc hBoxCount).trans_eq (mul_comm _ _)
end
end XuGap.ActualFlagCoverFromBox851
#print axioms XuGap.ActualFlagCoverFromBox851.actualLargeCoarseInput
#print axioms XuGap.ActualFlagCoverFromBox851.actualFlagCoverFromPhysicalBox
#print axioms XuGap.ActualFlagCoverFromBox851.actualFineFlagWitnessCard
#print axioms XuGap.ActualFlagCoverFromBox851.actualNoiseFlagWitnessCard
