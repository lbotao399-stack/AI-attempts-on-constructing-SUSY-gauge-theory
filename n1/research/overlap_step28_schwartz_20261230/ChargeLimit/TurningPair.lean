import ChargeLimit.TiedHeight
import ChargeLimit.RotationCharts

/-! At the exceptional pair the sine of the angle times the
spatial separation fixes the time orientation. The inequality
is independent of the common time height. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Rotation
open Ordered
variable {k : ℕ} {i j : Fin k} {θ : ℝ} {x : Points k}

def InWedge (i j : Fin k) (x : Points k) : Prop := |x i 3-x j 3| < x i 2-x j 2

lemma chart_two (j : Fin k) (t θ : ℝ) (x : Points k) (a : Fin k) :
    (chartAt θ id (tied j t 0 x) a 2).im = -(Real.sin θ)*x a 3 := by
  simp [chartAt,Wedge.move,Wedge.motion,angle_cos,angle_sin,tied,layer,shifted,
    -ofReal_sin,-ofReal_cos,mul_re,mul_im]

lemma chart_time (j : Fin k) (t θ : ℝ) (x : Points k) (a : Fin k) :
    (chartAt θ id (tied j t 0 x) a 3).im =
      -(Real.cos θ)*t*date j a - Real.sin θ*x a 2 := by
  simp [chartAt,Wedge.move,Wedge.motion,angle_cos,angle_sin,tied,layer,shifted,
    -ofReal_sin,-ofReal_cos,mul_re,mul_im]
  ring

lemma turn_inside (hij : i.val + 1 = j.val) (t : ℝ)
    (hs : 0 < Real.sin θ * (x i 2-x j 2))
    (hw : (x i 3-x j 3)^2 < (x i 2-x j 2)^2) :
    chartAt θ id (tied j t 0 x) ∈ inside i j := by
  let z := chartAt θ id (tied j t 0 x)
  have he : (z i 3-z j 3).im = -(Real.sin θ*(x i 2-x j 2)) := by
    rw [sub_im,chart_time,chart_time,date_eq hij]
    ring
  have ht : (z i 2-z j 2).im = -(Real.sin θ*(x i 3-x j 3)) := by
    rw [sub_im,chart_two,chart_two]
    ring
  refine ⟨he.trans_lt (neg_neg_of_pos hs),?_⟩
  have h0 (a : Fin k) : (z a 0).im = 0 := by simp [z,chartAt,Wedge.move,Wedge.motion,tied_space]
  have h1 (a : Fin k) : (z a 1).im = 0 := by simp [z,chartAt,Wedge.move,Wedge.motion,tied_space]
  have hn : Real.sin θ ≠ 0 := left_ne_zero_of_mul hs.ne'
  change 0 < lorentzForm (fun μ => (z i μ-z j μ).im) (fun μ => (z i μ-z j μ).im)
  simp only [lorentzForm,Fin.sum_univ_four,he,ht]
  simp [metric,h0,h1]
  nlinarith [mul_lt_mul_of_pos_left hw (sq_pos_of_ne_zero hn)]

lemma InWedge.turn (hx : InWedge i j x) (hij : i.val + 1 = j.val) (t : ℝ)
    (hθ : 0 < Real.sin θ) :
    chartAt θ id (tied j t 0 x) ∈ inside i j ∧
    chartAt (-θ) id (tied j t 0 (x ∘ Equiv.swap i j)) ∈ inside i j := by
  have hp := (abs_nonneg _).trans_lt hx
  have he : (x i 3-x j 3)^2 < (x i 2-x j 2)^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) hp.le).mpr hx
  refine ⟨turn_inside hij t (mul_pos hθ hp) he,turn_inside hij t ?_ ?_⟩
  · simp only [Real.sin_neg,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    nlinarith [mul_pos hθ hp]
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  nlinarith

end ChargeLimit.Rotation
