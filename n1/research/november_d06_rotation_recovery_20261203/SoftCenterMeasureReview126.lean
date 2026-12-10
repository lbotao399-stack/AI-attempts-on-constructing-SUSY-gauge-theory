import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace D06SoftCenterReview126

theorem gate_powers :
  4*(109845/64000:ℝ)-4=45845/16000 ∧ 3/4*(4*(109845/64000:ℝ)-4)>2 := by norm_num

theorem decoder_power : 18/5 < 4*(6-Real.sqrt (26:ℝ)) := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤26 by norm_num)
  have hN := Real.sqrt_nonneg (26:ℝ)
  have hu : Real.sqrt (26:ℝ) < 51/10 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show (0:ℝ) ≤ Real.sqrt 26 + 51/10 by linarith)]
  linarith

-- Tail integral of 2s has polynomial coefficient t²+2t/lambda+2/lambda².
theorem cutoff_cost (B L l : ℝ) (h : l^2*B=L) (hl : l ≠ 0) :
  (2*L/l)^2 + 2*(2*L/l)/l + 2/l^2 = 4*B*L + 4*B + 2/l^2 := by
  field_simp [hl]; nlinarith [congrArg (fun z : ℝ => z*L) h]

theorem cost_bound (B L : ℝ) (hb:0≤B) (hL:1≤L) :
   4*B*L+4*B+2*B/L ≤ 10*B*L := by
  have hl : 0 < L := by linarith
  have a : B/L ≤ B := (div_le_iff₀ hl).mpr (by nlinarith [mul_nonneg hb (sub_nonneg.mpr hL)])
  have b : 2*B/L=2*(B/L) := by ring
  rw [b]; nlinarith [mul_nonneg hb (sub_nonneg.mpr hL)]

#print axioms gate_powers
#print axioms decoder_power
#print axioms cutoff_cost
#print axioms cost_bound
end D06SoftCenterReview126
