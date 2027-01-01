import XuGap.WilsonWord

/-!
# Covariance, locality tests and energy growth of the finite part

Take a common weighted Banach space for a finite list. A tested
commutator in a spacelike separated region is a continuous linear
functional there. Boosting, translating or taking a charge may
require the larger weights of a different target space.
-/

open Filter Topology MeasureTheory

noncomputable section

namespace XuGap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] (A : WilsonWord E) (F : FinitePart)

variable [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ H] [CompleteSpace H]

theorem WilsonWord.kernel (L : E →L[ℂ] H)
    (h : ∀ t, 0 ≤ t → L (A.field t) = 0) :
    L (A.integrated F) = 0 := by
  refine ((A.radial F).map L).unique ((F.constant 0).congr ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← L.intervalIntegral_comp_comm (A.field_local ht)]
  have he : Set.EqOn (fun u => L (A.field u)) (fun _ => (0 : H)) (Set.uIcc 0 t) := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    exact h u hu.1
  simp only [intervalIntegral.integral_congr he, intervalIntegral.integral_zero]

/-- The radial coefficient before taking the gradient is a linear map
on the dotted spinor. A different subtraction for each direction would
not suffice. -/
def integratedLinear {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (B : Z → WilsonWord E) (b : ℝ → Z →ₗ[ℂ] E)
    (hb : ∀ z t, 0 ≤ t → (B z).field t = b t z) : Z →ₗ[ℂ] E where
  toFun z := (B z).integrated F
  map_add' z w := by
    refine ((B (z+w)).radial F).unique
      ((((B z).radial F).add ((B w).radial F)).congr ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [← intervalIntegral.integral_add ((B z).field_local ht) ((B w).field_local ht)]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    simp only [hb _ _ hu.1, map_add]
  map_smul' c z := by
    refine ((B (c • z)).radial F).unique ((((B z).radial F).smul c).congr ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    simp only [hb _ _ hu.1, map_smul]

end XuGap
