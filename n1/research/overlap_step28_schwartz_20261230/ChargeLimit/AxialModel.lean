import ChargeLimit.AxialCutoff
import ChargeLimit.IndexWindow
import ChargeLimit.GaussianWords

/-! Identify every ingredient of the auxiliary symmetry on the
admissible links. Neither an invertible overlap kernel nor a
normalization by its determinant is required. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Finite
variable {N : ℕ+}

lemma quarter_acts (U : GaugeField (N*2)) :
    Acts U (Paper.subst (diagonal quarter)) := by
  intro x l
  cases l with
  | bilinear u =>
    rw [phase,neg_one_smul]
    exact quarter_bilinear x u
  | strength ρ σ α =>
    have hg (p : Component N) : Paper.subst (diagonal quarter) (gluino p) =
        quarter p • gluino p := subst_diagonal _ p
    simp only [bare,latticeField,map_sum,map_smul,hg,Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

lemma invariant_eval (cut : Lattice N) (V : GaugeField N) (h : Paper.Regular V)
    {j : ℤ} (hj : latticeIndex cut V = 4 * j) (X : Grassmann N) :
    eval (onSpin chargeConj * overlap cut V) (shiftedField N (Paper.subst (diagonal quarter) X)) =
      eval (onSpin chargeConj * overlap cut V) (shiftedField N X) := by
  have he : Complex.exp (I * ((Real.pi/2:ℝ):ℂ) * (4 * j)) = 1 := by
    rw [show I * ((Real.pi/2:ℝ):ℂ) * (4 * j) = j * (2 * Real.pi * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I j
  rw [eval_shifted,eval_shifted,← site_quarter,fiber_rotation cut V h,hj,he,one_mul]

theorem IndexWindow.axial {c : SU2 → ℝ} (h : IndexWindow N c) (β : ℝ) :
    Axial N β c := by
  intro U hu
  obtain ⟨hr,j,hj⟩ := h β U hu
  exact ⟨{
    J := eval (kernel N U)
    F := Paper.subst (diagonal quarter)
    c := partition N
    ne := partition_ne N
    six := six
    parts := eval_parts _
    physical_mean := eval_physical _
    acts := quarter_acts U
    invariant := invariant_eval (opposite N) (fermionLinks U) hr hj }⟩

end ChargeLimit.Finite
