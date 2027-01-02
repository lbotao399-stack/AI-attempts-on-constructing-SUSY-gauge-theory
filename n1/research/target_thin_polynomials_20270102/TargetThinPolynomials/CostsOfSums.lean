import TargetThinPolynomials.Weights

/-! An estimate only on the nonzero summands suffices. The two sides may have different ordered prefixes and the same scalar weights. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetThinRows TargetThinVolume
variable {α ι : Type} [Fintype ι]
def totalWeight (z : α → ι → ℂ) (a : α) := ∑ i, ‖z a i‖

theorem totalWeight_nn (z : α → ι → ℂ) (a : α) : 0 ≤ totalWeight z a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem compare_combine (hc : IsCutoff c) (z : ι → ℂ)
    {F G : ι → Observable N} {L R L' R' : Observable N}
    (hF : ∀ i, Tame (F i)) (hG : ∀ i, Tame (G i))
    (hL : Tame L) (hR : Tame R) (hL' : Tame L') (hR' : Tame R')
    (h : ∀ i, z i ≠ 0 →
      ‖expectation β c (L * F i * R) - expectation β c (L' * G i * R')‖ ≤ B) :
    ‖expectation β c (L * (combine z F * R)) -
      expectation β c (L' * (combine z G * R'))‖ ≤ (∑ i, ‖z i‖) * B := by
  rw [expectation_combine hc z hF hL hR,expectation_combine hc z hG hL' hR',
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,norm_mul]
  by_cases hz : z i = 0
  · simp only [hz,norm_zero,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (h i hz) (norm_nonneg _)

def liveList (z : α → ι → ℂ) (w : List α) (l : List (α × ι)) :=
  l.map Prod.fst = w ∧ ∀ i ∈ l, z i.1 i.2 ≠ 0

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.totalWeight
#print axioms TargetThinPolynomials.totalWeight_nn
#print axioms TargetThinPolynomials.compare_combine
#print axioms TargetThinPolynomials.liveList
