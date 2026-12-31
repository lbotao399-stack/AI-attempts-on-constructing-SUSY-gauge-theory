import VacuumShare.Original

/-! Two analytic controls. These models use the same coupling shifts and growth condition. They make no claim about a gauge measure. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

def exampleRow (t : ℝ) : Model where
  R := 32
  lo := 0
  hi := 4
  C₁ := 1
  k := 1
  K := 1
  V i := Real.exp i
  F _ _ _ := 1
  FP i _ z := Complex.exp (1 + t * Complex.exp ((i:ℂ) - z))
  b i _ z := z - i
  q _ _ u := Real.exp (1 + t * Real.exp (-u))

theorem actual (t : ℝ) (i N : ℕ) (x : ℝ) :
    (exampleRow t).FP i N x = (Real.exp (1+t*Real.exp ((i:ℝ)-x)) : ℂ) := by
  simp [exampleRow, Complex.ofReal_exp]

theorem row_high {t : ℝ} (h : 0 ≤ t) (i N : ℕ) (z : ℂ)
    (hz : z ∈ Metric.ball (0:ℂ) 32) :
    ‖(exampleRow t).FP i N z‖ ≤ Real.exp ((1+t*Real.exp 32)*Real.exp i) := by
  change ‖Complex.exp (1 + (t : ℂ) * Complex.exp ((i:ℂ) - z))‖ ≤ _
  rw [Complex.norm_exp,Real.exp_le_exp,Complex.add_re,Complex.one_re,Complex.re_ofReal_mul]
  have b : -z.re ≤ 32 := by
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hz.le)
  have u : (Complex.exp ((i:ℂ)-z)).re ≤ Real.exp 32 * Real.exp i := by
    apply (Complex.re_le_norm _).trans
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, Complex.sub_re, Complex.natCast_re]
    linarith
  have v : 1 ≤ Real.exp (i:ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_left u h]

theorem example_point {t : ℝ} (h : 0 ≤ t) : JointPoint (exampleRow t) := by
  refine ⟨0,fun i N => ⟨0,by norm_num [exampleRow],?_,?_⟩⟩
  · rw [actual,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,zero_mul,neg_zero]
    positivity
  · simp [exampleRow]

end VacuumShare

#print axioms VacuumShare.actual
#print axioms VacuumShare.row_high
#print axioms VacuumShare.example_point
