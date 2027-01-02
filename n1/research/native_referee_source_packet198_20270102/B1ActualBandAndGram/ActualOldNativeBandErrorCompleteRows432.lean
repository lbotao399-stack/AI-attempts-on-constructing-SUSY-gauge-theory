import ActualOldNativeBandErrorPathRows432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "Pth" => ActualOldNativeTwoBandPaths432×Fin 4

theorem actualOldNativeBandErrorEnvelopeScale432(F:LiftVector→Fin 4→Fin 4→ℂ)(η K:ℝ)
    (stride:ℕ)(a:ℝ)(s t:Fin 4)(p:Pth):
    actualOldNativeBandErrorEnvelope432 F η K stride a s t p=
      η*actualOldNativeBandErrorEnvelope432 F 1 K stride a s t p:=by
  unfold actualOldNativeBandErrorEnvelope432
  ring

def actualOldNativeBandErrorFourierRowBudget432(F:LiftVector→Fin 4→Fin 4→ℂ)(K:ℝ)
    (stride:ℕ)(a:ℝ)(s:Fin 4):ℝ≥0∞:=
  ∑'p:Pth,ENNReal.ofReal (3*∑t:Fin 4,actualOldNativeBandErrorEnvelope432 F 1 K stride a s t p)

def actualOldNativeBandErrorFourierColBudget432(F:LiftVector→Fin 4→Fin 4→ℂ)(K:ℝ)
    (stride:ℕ)(a:ℝ)(t:Fin 4):ℝ≥0∞:=
  ∑'p:Pth,ENNReal.ofReal (3*∑s:Fin 4,actualOldNativeBandErrorEnvelope432 F 1 K stride a s t p)

theorem actualOldNativeBandErrorCompleteRow432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (hη:0<η)(hK:0<K)(i:Spin)(c:Fin 3):
    let E:=actualOldNativeBandError432 F U cut η K rm stride a
    (∑'p:Pth,ENNReal.ofReal (∑j:Spin,∑d:Fin 3,E.weight i j p*‖E.coeff i j p c d‖))≤
      ENNReal.ofReal η*actualOldNativeBandErrorFourierRowBudget432 F K stride a i.2:=by
  dsimp only
  unfold actualOldNativeBandErrorFourierRowBudget432
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  have hp:=actualOldNativeBandErrorPathRow432 F U cut η K rm stride a hη hK i p c
  calc
    _ ≤ ENNReal.ofReal (3*∑t:Fin 4,actualOldNativeBandErrorEnvelope432 F η K stride a i.2 t p) :=
      ENNReal.ofReal_le_ofReal hp
    _ = _:=by
      simp only [actualOldNativeBandErrorEnvelopeScale432 F η K stride a i.2]
      rw [←Finset.mul_sum,mul_left_comm,ENNReal.ofReal_mul hη.le]

theorem actualOldNativeBandErrorCompleteCol432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (hη:0<η)(hK:0<K)(j:Spin)(d:Fin 3):
    let E:=actualOldNativeBandError432 F U cut η K rm stride a
    (∑'p:Pth,ENNReal.ofReal (∑i:Spin,∑c:Fin 3,E.weight i j p*‖E.coeff i j p c d‖))≤
      ENNReal.ofReal η*actualOldNativeBandErrorFourierColBudget432 F K stride a j.2:=by
  dsimp only
  unfold actualOldNativeBandErrorFourierColBudget432
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  have hp:=actualOldNativeBandErrorPathCol432 F U cut η K rm stride a hη hK j p d
  calc
    _ ≤ ENNReal.ofReal (3*∑s:Fin 4,actualOldNativeBandErrorEnvelope432 F η K stride a s j.2 p) :=
      ENNReal.ofReal_le_ofReal hp
    _ = _:=by
      simp only [actualOldNativeBandErrorEnvelopeScale432 F η K stride a]
      rw [←Finset.mul_sum,mul_left_comm,ENNReal.ofReal_mul hη.le]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorCompleteRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorCompleteCol432
