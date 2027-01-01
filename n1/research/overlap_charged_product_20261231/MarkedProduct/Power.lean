import MarkedProduct.Cancel
import MarkedProduct.Local

/-! Uniform two-sided powers for the actual column. Separate parameters for the two sides avoid assuming the limiting beta slope. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

structure Rates where
  L : ℝ
  κ : ℝ
  a : ℝ
  A : ℝ
  C : ℝ
  D : ℝ
  d : ℝ
  step : 1 < L
  pole : 0 < κ
  slow : 0 < a
  fast : 0 < A

variable (r : Rates)

def Rates.correction : ℝ :=
  loss r.a r.D (r.C + r.C/r.d) (tailBudget r.C r.d)

def Rates.low : ℝ := r.κ * Real.log r.L * r.A⁻¹
def Rates.high : ℝ := r.κ * Real.log r.L * r.a⁻¹
def Rates.floor : ℝ := (9/25)*Real.exp (-(r.correction + r.low))
def Rates.ceiling : ℝ := (25/9)*Real.exp r.correction

theorem low_pos : 0 < r.low :=
  mul_pos (mul_pos r.pole (Real.log_pos r.step)) (inv_pos.mpr r.fast)

theorem high_pos : 0 < r.high :=
  mul_pos (mul_pos r.pole (Real.log_pos r.step)) (inv_pos.mpr r.slow)

theorem floor_pos : 0 < r.floor := by unfold Rates.floor; positivity

theorem ceiling_pos : 0 < r.ceiling := by unfold Rates.ceiling; positivity

structure Witness (r : Rates) (v β : ℕ → ℝ) (q N : ℕ) : Prop where
  track : Track β r.a r.A r.D q
  marked : ∃ w x : ℕ → ℝ, Joint v w q N ∧ LocalData β w x r.L r.κ r.C r.d q

theorem actual_power {v β : ℕ → ℝ} {q N : ℕ} (z : Witness r v β q N) :
    r.floor * (len q)^r.low ≤ |first v q| ∧ |first v q| ≤ r.ceiling * (len q)^r.high := by
  obtain ⟨w,x,t,e⟩ := z.marked
  have c := e.bound
  have b := e.slope
  obtain ⟨p,s⟩ := growth r.step r.pole
    (show 0 ≤ r.C + r.C/r.d by positivity) z.track (loop_of_local e)
  obtain ⟨y,h⟩ := cost_bounds t
  have log : ∀ a : ℝ, (len q)^a = Real.exp (a * Real.log (len q)) := fun a =>
    (Real.rpow_def_of_pos (len_pos q) a).trans (congrArg Real.exp (mul_comm _ _))
  constructor
  · apply le_trans _ y
    rw [Rates.floor,mul_assoc,log,← Real.exp_add,add_comm,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr p) (by norm_num)
  · apply h.trans
    rw [Rates.ceiling,mul_assoc,log,← Real.exp_add,add_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr s) (by norm_num)

end MarkedProduct

#print axioms MarkedProduct.low_pos
#print axioms MarkedProduct.high_pos
#print axioms MarkedProduct.floor_pos
#print axioms MarkedProduct.ceiling_pos
#print axioms MarkedProduct.actual_power
