import ActualOldNativeBandErrorEntryEnvelope432
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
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

theorem actualOldNativeBandErrorEnvelopeNonneg432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (η K:ℝ)(stride:ℕ)(a:ℝ)(s t:Fin 4)(p:Pth)(hη:0<η)(hK:0<K):
    0≤actualOldNativeBandErrorEnvelope432 F η K stride a s t p:=by
  unfold actualOldNativeBandErrorEnvelope432
  positivity

theorem actualOldNativeBandErrorPathRow432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (hη:0<η)(hK:0<K)(i:Spin)(p:Pth)(c:Fin 3):
    let E:=actualOldNativeBandError432 F U cut η K rm stride a
    ∑j:Spin,∑d:Fin 3,E.weight i j p*‖E.coeff i j p c d‖ ≤
      3*∑t:Fin 4,actualOldNativeBandErrorEnvelope432 F η K stride a i.2 t p:=by
  classical
  dsimp only
  let x:=endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)
  calc
    _ ≤ ∑j:Spin,∑d:Fin 3,(if x=j.1 then actualOldNativeBandErrorEnvelope432 F η K stride a i.2 j.2 p else 0) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro d _
      exact actualOldNativeBandErrorEntryEnvelope432 F U cut η K rm stride a hη hK i j p c d
    _ = _:=by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.sum_eq_single x]
      · simp [Finset.mul_sum]
      · intro z _ hz; simp [Ne.symm hz]
      · simp

theorem actualOldNativeBandErrorPathCol432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (hη:0<η)(hK:0<K)(j:Spin)(p:Pth)(d:Fin 3):
    let E:=actualOldNativeBandError432 F U cut η K rm stride a
    ∑i:Spin,∑c:Fin 3,E.weight i j p*‖E.coeff i j p c d‖ ≤
      3*∑s:Fin 4,actualOldNativeBandErrorEnvelope432 F η K stride a s j.2 p:=by
  classical
  dsimp only
  let f:=fun x:Site n=>endSigned x (actualOldNativeBandJoinedRoute432 p.1)
  have hf:Function.Injective f:=actualOldNativeBandEndInjective432 _
  calc
    _ ≤ ∑i:Spin,∑c:Fin 3,(if f i.1=j.1 then actualOldNativeBandErrorEnvelope432 F η K stride a i.2 j.2 p else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro c _
      exact actualOldNativeBandErrorEntryEnvelope432 F U cut η K rm stride a hη hK i j p c d
    _ ≤ _:=by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
      by_cases h:∃x:Site n,f x=j.1
      · obtain ⟨x,hx⟩:=h
        rw [Finset.sum_eq_single x]
        · simp [hx,Finset.mul_sum]
        · intro z _ hz
          have hn:f z≠j.1:=fun he=>hz (hf (he.trans hx.symm))
          simp [hn]
        · simp
      · have he:∀x:Site n,f x≠j.1:=fun x hx=>h ⟨x,hx⟩
        simp [he]
        exact Finset.sum_nonneg (fun s _=>actualOldNativeBandErrorEnvelopeNonneg432 F η K stride a s j.2 p hη hK)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorPathRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorPathCol432
