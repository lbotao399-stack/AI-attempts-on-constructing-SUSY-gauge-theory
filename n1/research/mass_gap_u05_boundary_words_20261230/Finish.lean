import BoundaryWords.RightOrder

/-! Extend the right identity to arbitrary spin and colour rows, allowing reflection to mix generators. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}

def finalCut (f : Slot n → ℂ) : Obs n →ₗ[ℂ] Obs n := ∑ i, f i • rearCut (contact i)

omit [NeZero n] in
theorem final_apply (f : Slot n → ℂ) (X : Obs n) :
    finalCut f X = ∑ i, f i • rearCut (contact i) X := by
  simp [finalCut,LinearMap.sum_apply]

theorem order_row (f : Slot n → ℂ) (X : Obs n) :
    order (X * row f) = order X * row f - order (finalCut f X) := by
  simp only [row,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,order_right,smul_sub,
    Finset.sum_sub_distrib,final_apply]

theorem rear_row (f g : Slot n → ℂ) (X : Obs n) :
    rearCut f (X * row g) = -(rearCut f X * row g) - (∑ j, f j * g j) • X := by
  simp only [row,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,rear_right,smul_sub,
    smul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_smul]
  simp only [smul_smul,mul_comm (f _)]

theorem final_row (f g : Slot n → ℂ) (X : Obs n) :
    finalCut f (X * row g) = -(finalCut f X * row g) -
      (∑ i, f i * ∑ j, contact i j * g j) • X := by
  simp only [final_apply,rear_row,Finset.sum_mul,smul_mul_assoc,smul_sub,
    smul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_smul,← smul_smul]

#print axioms BoundaryWords.finalCut
#print axioms BoundaryWords.final_apply
#print axioms BoundaryWords.order_row
#print axioms BoundaryWords.rear_row
#print axioms BoundaryWords.final_row

end BoundaryWords
end
