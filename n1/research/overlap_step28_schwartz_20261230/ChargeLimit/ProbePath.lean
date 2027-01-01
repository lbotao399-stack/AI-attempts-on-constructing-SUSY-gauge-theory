import ChargeLimit.ProbeTaylor

/-! Replacing a curved path by its tangent in a quadratic term costs only a cubic error. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


open Chart (diag hessian)

structure Tangent (X W : E) (D t : ℝ) : Prop where
  x : ‖X‖ ≤ |t| * D
  w : ‖W‖ ≤ D
  rem : ‖X - t • W‖ ≤ (|t| * D) ^ 2

variable {X W : E} {D t : ℝ}

lemma Tangent.nonneg (h : Tangent X W D t) : 0 ≤ D := (norm_nonneg W).trans h.w

lemma Jet.hess (h : Jet f 0 A K) {a b : ℝ} (hu : ‖X‖ ≤ a) (hv : ‖W‖ ≤ b) :
    |hessian f 0 X W| ≤ A * K^2 * a * b := by
  have hb := h.norm 2 (by decide)
  rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hb
  exact ((hessian f 0 X).le_opNorm_of_le hv).trans
    (mul_le_mul_of_nonneg_right (((hessian f 0).le_opNorm_of_le hu).trans
      (mul_le_mul_of_nonneg_right hb ((norm_nonneg _).trans hu))) ((norm_nonneg _).trans hv))

lemma Jet.bend (h : Jet f 0 A K) (hu : Tangent X W D t) :
    |diag f 0 X - t^2 * diag f 0 W| ≤ 2*A*K^2*(|t| * D)^3 := by
  have hw : ‖t • W‖ ≤ |t| * D := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu.w (abs_nonneg _)
  have he : diag f 0 X - t^2 * diag f 0 W =
      hessian f 0 (X - t • W) X + hessian f 0 (t • W) (X - t • W) := by
    simp only [diag,map_sub,map_smul,sub_apply,
      smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (h.hess hu.rem hu.x) (h.hess hw hu.rem)).trans_eq
    (by ring))

lemma Jet.curve (hu : Tangent X W D t) (hK : 1 ≤ K)
    (h : ∀ z, ‖z‖ ≤ |t| * D → Jet f z A K) :
    |f X - f 0 - fderiv ℝ f 0 X - t^2 * (diag f 0 W / 2)| ≤
      2*A*K^3*(|t| * D)^3 := by
  have h0 := h 0 ((by simp : ‖(0:E)‖ ≤ ‖X‖).trans hu.x)
  have hx := (Jet.taylor (x:=X) (fun z hz => h z (hz.trans hu.x))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu.x 3)
      (mul_nonneg h0.a (pow_nonneg h0.k _)))
  have hb := (h0.bend hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide : 2 ≤ 3))
      (mul_nonneg (by norm_num) h0.a)) (pow_nonneg ((norm_nonneg _).trans hu.x) _))
  rw [abs_le] at hx hb ⊢
  constructor <;> linarith

end ChargeLimit.Laplace.Probe
