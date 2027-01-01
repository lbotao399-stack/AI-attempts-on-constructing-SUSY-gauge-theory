import ChargeLimit.ProbeAverage

/-! Two real probes of the centred integral can be compared without measuring any differentiated integrands. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


def slope (y b t : ℝ) := (y - b) / t^2

variable {X Y W : E} {D t u : ℝ} {T : Turns E}

structure Sample (T : Turns E) (f : E → ℝ) (X W : E) (D A K t : ℝ) : Prop where
  tangent : Tangent X W D t
  scale : 1 ≤ K
  nz : t ≠ 0
  small : K * D * |t| ≤ 1
  bound : ∀ z, ‖z‖ ≤ |t| * D → Jet f z A K

lemma Sample.error (h : Sample T f X W D A K t) :
    |slope (T.avg f X) (f 0) t - T.q f W| ≤ 2 * A * (K*D)^3 * |t| := by
  have ht := h.nz
  rw [slope, div_sub' (pow_ne_zero 2 ht), abs_div,abs_of_pos (sq_pos_of_ne_zero ht)]
  refine (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr ?_
  refine (T.taylor h.tangent h.scale h.bound).trans_eq ?_
  rw [mul_pow |t| D, show |t| ^ 3 = |t| * t^2 by rw [pow_succ, sq_abs,mul_comm]]
  ring

lemma Sample.size (h : Sample T f X W D A K t) :
    |slope (T.avg f X) (f 0) t| ≤ 3 * A * (K*D)^2 := by
  have h0 := h.bound 0 ((by simp : ‖(0:E)‖ ≤ ‖X‖).trans h.tangent.x)
  have hb := mul_le_mul_of_nonneg_left h.small
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h0.a) (sq_nonneg (K*D)))
  have hq := T.quad h0 h.tangent.w
  linarith [h.error, abs_sub_abs_le_abs_sub (slope (T.avg f X) (f 0) t) (T.q f W)]

lemma Sample.compare (h : Sample T f X W D A K t) (i : Sample T f Y W D A K u) :
    |slope (T.avg f X) (f 0) t - slope (T.avg f Y) (f 0) u| ≤
      2 * A * (K*D)^3 * (|t| + |u|) := by
  rw [mul_add]
  refine (abs_sub_le _ (T.q f W) _).trans (add_le_add h.error ?_)
  rw [abs_sub_comm]
  exact i.error

end ChargeLimit.Laplace.Probe
