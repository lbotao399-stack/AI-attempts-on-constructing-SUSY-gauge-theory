import ChargeLimit.ForceTurn

/-! Multiply a continuous envelope by a bounded measurable mark. All
results apply to the full fine space and to either Haar section. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℂ} {a : X → ℝ} {u : X → ℂ}

lemma marked_sq (ha : Continuous a) (hf : Tame f) :
    Integrable (fun x => a x * ‖f x‖^2) μ := by
  obtain ⟨h,C,b⟩ := tame_scalar hf
  have hi : Integrable a μ :=
    ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hi.mul_bdd (c:=C^2) (h.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (b x) _

lemma marked_pair (hu : Continuous u) (hf : Tame f) (hg : Tame g) :
    Integrable (fun x => u x * f x * g x) μ := by
  obtain ⟨h,C,b⟩ := tame_scalar hf
  obtain ⟨k,D,d⟩ := tame_scalar hg
  have hi : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (hi.mul_bdd h.aestronglyMeasurable (ae_of_all _ b)).mul_bdd
    k.aestronglyMeasurable (ae_of_all _ d)

end ChargeLimit.Force
