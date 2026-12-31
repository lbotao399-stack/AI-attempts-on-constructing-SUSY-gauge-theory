import ChargeLimit.StripRead
import Paper.Target

/-! A tube path adapted to the exact `shifted` and `euclidean`
conventions of the target. Only times are rescaled. -/
noncomputable section
open Paper Complex
open scoped Real
namespace ChargeLimit.Ordered

abbrev Points (k : ℕ) := Fin k → Paper.Space
abbrev ComplexPoints (k : ℕ) := Fin k → Fin 4 → ℂ
variable {k : ℕ} {ε R : ℝ}

def tick (ε : ℝ) (j : Fin k) := ε * ((k:ℝ) - j.val)
def speed (ε R : ℝ) := ε / (2*R+1) / (2*π)

lemma speed_pos (he : 0 < ε) (hR : 0 ≤ R) : 0 < speed ε R := by
  unfold speed
  positivity

def path (ε R : ℝ) (v : ℂ) (x : Points k) : ComplexPoints k := fun i μ =>
  if μ = 3 then chart (speed ε R) v * x i 3 - tick ε i * I else x i μ

lemma path_end (he : 0 < ε) (hR : 0 ≤ R) (x : Points k) :
    path ε R (endpoint (speed ε R)) x = shifted ε x := by
  funext i μ
  by_cases hm : μ = 3 <;> simp [path,hm,chart_endpoint (speed_pos he hR),shifted,tick]

def movedTime (ε r : ℝ) (x : Points k) (i : Fin k) := tick ε i - r*x i 3

lemma gap (he : 0 < ε) {i j : Fin k} (hij : i < j) : ε ≤ tick ε i - tick ε j := by
  have h : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  unfold tick
  nlinarith [mul_le_mul_of_nonneg_left h he.le]

lemma time_order (he : 0 < ε) (hR : 0 ≤ R) (v : ℂ) {x : Points k} (hx : ‖x‖ ≤ R)
    {i j : Fin k} (hij : i < j) :
    movedTime ε (chart (speed ε R) v).im x j < movedTime ε (chart (speed ε R) v).im x i := by
  have hb (i : Fin k) : |x i 3| ≤ R :=
    (Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le (x i) 3).trans ((norm_le_pi_norm x i).trans hx))
  have hd : |x i 3 - x j 3| < 2*R + 1 := by
    linarith [(abs_sub _ _).trans (add_le_add (hb i) (hb j))]
  have hc := chart_bound (speed_pos he hR) v
  rw [speed,div_mul_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)] at hc
  have hh := (mul_le_mul_of_nonneg_right hc (abs_nonneg (x i 3-x j 3))).trans_lt
    (mul_lt_mul_of_pos_left hd (by positivity))
  rw [← abs_mul,div_mul_cancel₀ _ (by positivity)] at hh
  unfold movedTime speed
  linarith [(le_abs_self _).trans_lt hh,gap he hij]

lemma path_tube (he : 0 < ε) (hR : 0 ≤ R) (v : ℂ) {x : Points k} (hx : ‖x‖ ≤ R) :
    path ε R v x ∈ tube k := by
  intro i j hij
  let t := movedTime ε (chart (speed ε R) v).im x
  have h : t j < t i := time_order he hR v hx hij
  have ht (μ : Fin 4) : (path ε R v x i μ - path ε R v x j μ).im =
      if μ = 3 then t j - t i else 0 := by
    by_cases hm : μ = 3
    · simp [path,hm,t,movedTime]; ring
    · simp [path,hm]
  constructor
  · simpa only [ht,if_true] using sub_neg.mpr h
  · simp only [lorentzForm,ht]
    simpa [metric,Fin.sum_univ_four,pow_two] using sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)

lemma path_diff (ε R : ℝ) (x : Points k) :
    DifferentiableOn ℂ (fun v => path ε R v x) (Metric.ball 0 1) := by
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro μ
  by_cases hm : μ = 3
  · simp only [path,if_pos hm]
    exact ((chart_diff _).mul_const _).sub_const _
  · simp only [path,if_neg hm]
    exact differentiableOn_const _

end ChargeLimit.Ordered
