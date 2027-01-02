import ActualOldNativeBareFixedRadiusBudget432
import ActualOldNativeDirectBareHTDSmooth432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "E" => (Link n×Fin 3→ℝ)
theorem actualOldNativeBareFixedRadiusFieldJet432(A:Config n→Op n)(r:ℕ)
    (rm:Link n→List Read)(stride:ℕ)(a p q s:ℝ)(hp:0≤p)(hq:0≤q)(hs:0≤s)
    (V:E→Config n)(S:Set E)
    (hSm:actualOldNativeDirectOpEntrySmooth432 (A ∘ V))
    (hZero:∀U x y,r<actualOldNativeBareBlockDist432 x y→∀i j:Fin 4×Fin 3,A U (x,i.1,i.2) (y,j.1,j.2)=0)
    (h0:∀v∈S,∀i j:Slot n,‖A (V v) i j‖≤p)
    (h1:∀v∈S,∀u:E,‖u‖≤1→∀i j:Slot n,‖deriv (fun t:ℝ=>A (V (v+t•u)) i j) 0‖≤q)
    (h2:∀v∈S,∀u:E,‖u‖≤1→∀i j:Slot n,‖iteratedDeriv 2 (fun t:ℝ=>A (V (v+t•u)) i j) 0‖≤s):
    let H:=actualOldNativeBarePhysicalBlockBank432 (A (V 0)) r rm stride a
    let F:ActualNativePathField432 H E:=fun i j _ v c d=>A (V v) (i.1,i.2,c) (j.1,j.2,d)
    let P:=actualOldNativeBareFixedRadiusEnvelope432 (A (V 0)) r rm stride a p q s hp hq hs
    ActualNativeCommonFieldJetBound432 H F P S:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j b c d
    exact hSm (i.1,i.2,c) (j.1,j.2,d)
  · intro i j b c d v hv
    dsimp only [actualOldNativeBareFixedRadiusEnvelope432]
    by_cases h:actualOldNativeBareBlockDist432 i.1 j.1≤r
    · rw [if_pos h]
      exact h0 v hv _ _
    · rw [if_neg h,hZero (V v) i.1 j.1 (lt_of_not_ge h) (i.2,c) (j.2,d),norm_zero]
  · intro i j b c d v hv u hu
    dsimp only [actualOldNativeBareFixedRadiusEnvelope432]
    by_cases h:actualOldNativeBareBlockDist432 i.1 j.1≤r
    · rw [if_pos h]
      exact h1 v hv u hu _ _
    · rw [if_neg h]
      have he:(fun t:ℝ=>A (V (v+t•u)) (i.1,i.2,c) (j.1,j.2,d))=fun _=>0:=
        funext fun t=>hZero (V (v+t•u)) i.1 j.1 (lt_of_not_ge h) (i.2,c) (j.2,d)
      rw [he,deriv_const,norm_zero]
  · intro i j b c d v hv u hu
    dsimp only [actualOldNativeBareFixedRadiusEnvelope432]
    by_cases h:actualOldNativeBareBlockDist432 i.1 j.1≤r
    · rw [if_pos h]
      exact h2 v hv u hu _ _
    · rw [if_neg h]
      have he:(fun t:ℝ=>A (V (v+t•u)) (i.1,i.2,c) (j.1,j.2,d))=fun _=>0:=
        funext fun t=>hZero (V (v+t•u)) i.1 j.1 (lt_of_not_ge h) (i.2,c) (j.2,d)
      rw [he]
      simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareFixedRadiusFieldJet432
