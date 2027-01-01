import ChargeLimit.TraceSecond

/-! Differentiate the logarithmic traces directly at any nonsingular matrix. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.TraceBound

open Matrix
variable {J : Type} [Fintype J] {A B C : Matrix J J ℝ} {M : ℝ}

open LogDet (Has Smooth speed secondTrace)
variable [DecidableEq J] {H : ℝ → Matrix J J ℝ} {t : ℝ}

def slope (H : ℝ → Matrix J J ℝ) (s : ℝ) := ((H s)⁻¹ * speed H s).trace

lemma twice (h : Smooth H t) (hn : (H t).det ≠ 0) :
    HasDerivAt (slope H) (secondTrace H t) t := by
  have he := ((h.has.inv hn).mul h.second).tr
  rw [secondTrace, pow_two, ← mul_assoc ((H t)⁻¹ * speed H t),sub_eq_neg_add]
  rw [neg_mul] at he
  exact he

def third (C A B D : Matrix J J ℝ) :=
  (C*D).trace - 3 * (C*A*C*B).trace + 2 * ((C*A)*(C*A)*(C*A)).trace

lemma triple (C A B D : Matrix J J ℝ) :
    (-(C*A*C)*B + C*D).trace -
      ((-(C*A*C)*A + C*B)*(C*A) + C*A*(-(C*A*C)*A + C*B)).trace = third C A B D := by
  simp only [third,neg_mul,add_mul,mul_add,mul_neg,trace_add,trace_neg,mul_assoc]
  have he := Matrix.trace_mul_comm (C*B) (C*A)
  simp only [mul_assoc] at he
  rw [he]
  ring

lemma three (h : Smooth H t) (hn : (H t).det ≠ 0) (hd : Has (speed (speed H)) A t) :
    HasDerivAt (secondTrace H) (third (H t)⁻¹ (speed H t) (speed (speed H) t) A) t := by
  have hi := h.has.inv hn
  have hf := hi.mul h.second
  have he := (hi.mul hd).tr.sub (hf.mul hf).tr
  rw [triple] at he
  convert! he using 1
  funext s
  rw [secondTrace,pow_two,Matrix.trace_sub]
  rfl

end ChargeLimit.TraceBound
