import TargetThinRows.Integration
import TargetThinRows.Damping

/-! An exact microscopic zero and the cost of deleting one or two letters survive a cutoff-dependent linear combination. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {k : ℕ+} {β : ℝ} {c : SU2 → ℝ} {ν : ℕ}

def Deleted (c : SU2 → ℝ) (β : ℝ) (R : Fin ν → Observable k) (W : Observable k)
    (y C p d : ℝ) : Prop :=
  ∀ j, Tame (R j) ∧ latticeIntegral β c (R j) = 0 ∧
    ‖latticeIntegral β c (R j * W)‖ ≤ discount C p d y * ‖vacuum k β c‖

theorem extend_price {H C y p d b : ℝ} (hy : 0 < y) :
    H * y^b * (discount C p d y * ‖vacuum k β c‖) =
      discount (H*C) (b+p) d y * ‖vacuum k β c‖ := by
  unfold discount
  rw [Real.rpow_add hy]
  ring

theorem deleted_sum (hc : IsCutoff c) {R : Fin ν → Observable k} {W : Observable k}
    (hw : Tame W) {H C y p d b : ℝ} (hy : 0 < y)
    (h : Deleted c β R W y C p d) {a : Fin ν → ℂ} (ha : ‖a‖ ≤ H * y^b) :
    let V := ∑ j, a j • R j
    Tame V ∧ latticeIntegral β c V = 0 ∧
      ‖latticeIntegral β c (V * W)‖ ≤
        discount ((ν:ℝ) * (H*C)) (b+p) d y * ‖vacuum k β c‖ := by
  have u : ∀ j, Tame (R j) := fun j => (h j).1
  dsimp only
  refine ⟨tame_sum (f := fun j => a j • R j) (fun j => constant_multiple _ (u j)) _,?_,?_⟩
  · rw [combine hc u]
    exact Finset.sum_eq_zero fun j _ => by rw [(h j).2.1, mul_zero]
  rw [right hc u hw]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin ν, discount (H*C) (b+p) d y * ‖vacuum k β c‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul,← extend_price hy]
      exact mul_le_mul ((norm_le_pi_norm a j).trans ha) (h j).2.2
        (norm_nonneg _) ((norm_nonneg _).trans ha)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,discount]
      ring

end
end TargetThinRows

#print axioms TargetThinRows.Deleted
#print axioms TargetThinRows.extend_price
#print axioms TargetThinRows.deleted_sum
