import ChargeLimit.ForceShift

/-! Move any action reserve to the front of the marked estimate. The
reduced-temperature majorants retain their joint cutoff factors. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

lemma weight_nonneg (hc : IsCutoff c) (β : ℝ) (U : GaugeField (N*2)) :
    0 ≤ weight β c U :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => hc.nonneg _)

lemma upper_nonneg (hc : IsCutoff c) (e : Edge (N*2)) (β : ℝ) (U : GaugeField (N*2)) :
    0 ≤ upper e β c U :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => hc.nonneg _)

def budget (K : Collar c) (e : Edge (N*2)) (z : ℂ) (β : ℝ) (U : GaugeField (N*2)) :=
  weight β c U * (costSq K z * upper e β c U)

lemma budget_nonneg (K : Collar c) (e : Edge (N*2)) (z : ℂ) (β : ℝ)
    (U : GaugeField (N*2)) : 0 ≤ budget K e z β U :=
  mul_nonneg (weight_nonneg K.valid _ _)
    (mul_nonneg (costSq_pos K z).le (upper_nonneg K.valid _ _ _))

lemma change_temp (K : Collar c) (e : Edge (N*2)) (z : ℂ) (β : ℝ)
    (U : GaugeField (N*2)) : budget K e z z.re U =
      Real.exp (-2 * (z.re-β) * action U) * budget K e z β U := by
  have hh : Real.exp (-z.re * action U) * Real.exp (-z.re * action U) =
      Real.exp (-2 * (z.re-β) * action U) *
        (Real.exp (-β * action U) * Real.exp (-β * action U)) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold budget weight upper
  rw [show ∀ x a b t : ℝ, x*a*(t*(x*b)) = x*x*(a*(t*b)) from by intros; ring,
      show ∀ x a b t : ℝ, x*a*(t*(x*b)) = x*x*(a*(t*b)) from by intros; ring,hh,mul_assoc]

theorem reserve_sq (K : Collar c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) {β L : ℝ} (hb : β ≤ z.re) (h : L ≤ action U) :
    ‖marked r e a z c U‖^2 ≤
      Real.exp (-2 * (z.re-β) * L) * budget K e z β U := by
  have k : ‖marked r e a z c U‖^2 ≤ budget K e z z.re U := shifted K r e a z U
  rw [change_temp K e z β] at k
  refine k.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (budget_nonneg _ _ _ _ _))
  exact mul_le_mul_of_nonpos_left h (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hb))

end ChargeLimit.Force
