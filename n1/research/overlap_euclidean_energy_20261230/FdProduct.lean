import FdCutClaim
import GoT.Lib.Point

/-!
# Weighted Leibniz bounds for compact truncation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

def truncate (g f : Test) : Test :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) g f

theorem weighted {u : ℕ → Test} (a : UniformCut u) (f : Test) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, SchwartzMap.seminorm ℂ k j (truncate (u n) f) ≤ C := by
  choose M m h using a.2.2
  let B := ContinuousLinearMap.mul ℝ ℂ
  let s (i : ℕ) := (j.choose i : ℝ) * M i * SchwartzMap.seminorm ℂ k (j - i) f
  have t : 0 ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), s i := by
    refine mul_nonneg (norm_nonneg B) (Finset.sum_nonneg ?_)
    intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (m i)) (apply_nonneg _ _)
  refine ⟨_,t,fun n => SchwartzMap.seminorm_le_bound ℂ k j _ t fun x => ?_⟩
  have y := B.norm_iteratedFDeriv_le_of_bilinear (u n).smooth' f.smooth' x
    (n := j) (mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left y (pow_nonneg (norm_nonneg x) k)).trans ?_
  rw [mul_left_comm,Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h i n x) (by positivity))
    (SchwartzMap.le_seminorm ℂ k (j - i) f x) (by positivity)
    (mul_nonneg (by positivity) (m i))

#print axioms FieldReconstruction.truncate
#print axioms FieldReconstruction.weighted
end FieldReconstruction
