import PhysicalWindows.Physical

/-! A center outside its physical column window costs at least r/25 in projected distance. Use the same exponent and shell sum on all periods. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)
variable {ρ σ μ M P Q r : ℝ}


theorem exterior (hr : 100 ≤ r) (i j : Coordinate (l*m))
    (bad : j ∉ (roster l m r (by linarith)).patch i) :
    r/25 ≤ distance l m o j i := by
  rw [membership,not_le] at bad
  rw [(geometry l m o).symm j i]
  linarith [projection_bound o i j]

def decay (ρ μ M P : ℝ) := min ρ (exponent ρ μ M P) / 4

theorem locality (l m : ℕ) [NeZero l] [NeZero m] (o : Index)
    (hp : 0 < ρ) (hm : 0 < μ) (lt : μ < M) (nn : 0 ≤ P) (hr : 100 ≤ r) :
    let σ := decay ρ μ M P
    Locality (roster l m r (by linarith)) (distance l m o) ρ μ M P σ (r/25)
      (total l (exponent ρ μ M P-2*σ)) := by
  have a : Spectral (distance l m o) ρ μ M P := ⟨geometry l m o,hp,hm,lt,nn⟩
  have h := a.constants.1
  have b := min_le_left ρ (exponent ρ μ M P)
  have c := min_le_right ρ (exponent ρ μ M P)
  have d : 0 < decay ρ μ M P := div_pos (lt_min hp h) (by norm_num)
  have hi : 2*decay ρ μ M P ≤ ρ := by unfold decay; linarith
  have hd : 0 < exponent ρ μ M P-2*decay ρ μ M P := by unfold decay; linarith
  exact ⟨d,hi,total_nn _ _,volume o hd,exterior o hr⟩

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.exterior
#print axioms XuGap.PhysicalWindows.decay
#print axioms XuGap.PhysicalWindows.locality
