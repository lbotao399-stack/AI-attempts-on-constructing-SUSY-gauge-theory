import TargetStressTransfer.Translated

/-! Smear the real-time translates of the bounded compression, with the original test normalization. Integration takes place on vectors. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate
def cost (f : GoT.Test) : ℝ := ∫ x, ‖f x‖

theorem cost_nonneg (f : GoT.Test) : 0 ≤ cost f := integral_nonneg (fun _ => norm_nonneg _)

omit [CompleteSpace H] in
theorem orbit_integrable (A : Op) (v : H) (f : GoT.Test) :
    Integrable (fun x => f x • orbit U A v x) := by
  refine (f.integrable.norm.mul_const (‖A‖*‖v‖)).mono'
    (f.continuous.smul (orbit_continuous U A v)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (orbit_bound U _ _ _) (norm_nonneg _)

def vectorIntegral (A : Op) (f : GoT.Test) : H →ₗ[ℂ] H where
  toFun v := ∫ x, f x • orbit U A v x
  map_add' v w := by
    simp only [orbit,map_add,smul_add]
    exact integral_add (orbit_integrable U A v f) (orbit_integrable U A w f)
  map_smul' c v := by
    change (∫ x, f x • U.trans x (A (U.trans (-x) (c • v)))) = c • _
    simp only [map_smul,smul_comm _ c]
    exact integral_smul c _

omit [CompleteSpace H] in
theorem vector_bound (A : Op) (f : GoT.Test) (v : H) :
    ‖vectorIntegral U A f v‖ ≤ cost f * ‖A‖ * ‖v‖ := by
  have h := norm_integral_le_of_norm_le (f := fun x => f x • orbit U A v x)
    (μ := volume) (f.integrable.norm.mul_const (‖A‖ * ‖v‖)) (ae_of_all _ fun x =>
      (norm_smul (f x) _).le.trans (mul_le_mul_of_nonneg_left (orbit_bound U A v x)
        (norm_nonneg _)))
  rw [integral_mul_const,← mul_assoc] at h
  exact h

def average (A : Op) (f : GoT.Test) : Op :=
  (vectorIntegral U A f).mkContinuous _ (vector_bound U A f)

omit [CompleteSpace H] in
theorem average_bound (A : Op) (f : GoT.Test) :
    ‖average U A f‖ ≤ cost f * ‖A‖ :=
  (average U A f).opNorm_le_bound (mul_nonneg (cost_nonneg _) (norm_nonneg _))
    (vector_bound U A f)

theorem average_entry (A : Op) (f : GoT.Test) (v w : H) :
    ⟪v,average U A f w⟫_ℂ = ∫ x, f x * entry U A v w x := by
  change ⟪v,∫ x, f x • orbit U A w x⟫_ℂ = _
  rw [← integral_inner (orbit_integrable U A w f)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [inner_smul_right,orbit,Move.inner_trans,entry])

end
end TargetStressTransfer

#print axioms TargetStressTransfer.cost
#print axioms TargetStressTransfer.cost_nonneg
#print axioms TargetStressTransfer.orbit_integrable
#print axioms TargetStressTransfer.vectorIntegral
#print axioms TargetStressTransfer.vector_bound
#print axioms TargetStressTransfer.average
#print axioms TargetStressTransfer.average_bound
#print axioms TargetStressTransfer.average_entry
