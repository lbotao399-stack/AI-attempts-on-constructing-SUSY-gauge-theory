import SeaGeometry.Unit
import Mathlib.Algebra.Order.Chebyshev

/-! A sparse counting-norm inequality on the original row slots, before any integration. The indexing set can include all roots. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots

variable {n : ℕ} {ι : Type*} {I : Finset ι} {B : ℕ}

theorem restricted_sum (f : ι → ℂ) {A : Finset ι} (ha : A ⊆ I)
    (h : ∀ i ∈ I, i ∉ A → f i = 0) (hb : A.card ≤ B) :
    ‖∑ i ∈ I, f i‖ ^ 2 ≤ (B:ℝ) * ∑ i ∈ I, ‖f i‖ ^ 2 := by
  rw [← Finset.sum_subset ha h]
  have he : (∑ i ∈ A, ‖f i‖)^2 ≤ (A.card:ℝ) * ∑ i ∈ A, ‖f i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (he.trans ?_)
  exact mul_le_mul (by exact_mod_cast hb)
    (Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem overlap_bound (f : ι → Row n) (A : Slot n → Finset ι)
    (ha : ∀ j, A j ⊆ I) (hm : ∀ j, ∀ i ∈ I, i ∉ A j → f i j = 0)
    (hb : ∀ j, (A j).card ≤ B) :
    ‖col (∑ i ∈ I, f i)‖^2 ≤ (B:ℝ) * ∑ i ∈ I, ‖col (f i)‖^2 := by
  simp only [row_square,Finset.sum_apply]
  rw [Finset.sum_comm (s:=I),Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => restricted_sum (fun i => f i j) (ha j) (hm j) (hb j)

theorem scaled_square (c : ℂ) (f : Row n) :
    ‖col (c • f)‖^2 = ‖c‖^2 * ‖col f‖^2 := by
  simp only [row_square,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

#print axioms XuGap.SeaGeometry.restricted_sum
#print axioms XuGap.SeaGeometry.overlap_bound
#print axioms XuGap.SeaGeometry.scaled_square

end XuGap.SeaGeometry
