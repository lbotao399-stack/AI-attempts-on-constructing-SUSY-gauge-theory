import XuGap.WardAdaptivePressure
import XuGap.WardAdaptiveCrossing

/-!
# A weighted ordinary reading on a selected two-mass cell
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def multiplier (j k : ℕ) : ℝ := 4^j/2^k

theorem multiplier_pos (j k : ℕ) : 0 < multiplier j k := by
  unfold multiplier
  positivity

theorem ratio_bucket {v : ℝ} (hv : 0 < v) (hs : 2*v < 1) {k : ℕ}
    (hl : liftMass A (2*v) ≤ 2^k * liftMass A v)
    (hu : 2^k * liftMass A v ≤ 2 * liftMass A (2*v)) :
    liftMass A v / 2^k ≤ ratio A v ∧ ratio A v ≤ 2 * (liftMass A v / 2^k) := by
  have ha := (liftMass_pos A hv (by linarith)).le
  have hb := liftMass_pos A (by positivity) hs
  rw [ratio,← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hb]
    linarith only [mul_le_mul_of_nonneg_left hl ha]
  · rw [div_le_div_iff₀ hb (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu ha]

theorem local_comparison {b : ℝ} (hb : 0 < b) {j k : ℕ}
    (hs : 2*radius b j^2 < 1) (hh : ∀ i, levels A i ≤ 1)
    (hc : count A 2 (radius b j) ≤ 16) (hp : j = 0 ∨ 16 ≤ count A 2 (radius b (j-1)))
    (hl : liftMass A (2*radius b j^2) ≤ 2^k * liftMass A (radius b j^2))
    (hu : 2^k * liftMass A (radius b j^2) ≤ 2 * liftMass A (2*radius b j^2)) :
    reference A 2 16 b ≤ (2 * Real.exp 4) * (multiplier j k * liftMass A (radius b j^2)) ∧
    multiplier j k * liftMass A (radius b j^2) ≤ (13 * Real.exp 2) * reference A 2 16 b := by
  have x := crossing A hb j hc hp
  have y := capped A (radius_pos hb _) hs hh hc
  have z := ratio_bucket A (pow_pos (radius_pos hb _) 2) hs hl hu
  have hw : 0 ≤ (4:ℝ)^j := by positivity
  have he : multiplier j k * liftMass A (radius b j^2) =
      4^j * (liftMass A (radius b j^2) / 2^k) := by unfold multiplier; ring
  rw [he]
  constructor
  · refine x.1.trans ((mul_le_mul_of_nonneg_left y.2 hw).trans ?_)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left z.2 (Real.exp_pos 4).le) hw).trans_eq ?_
    ring
  · refine (mul_le_mul_of_nonneg_left (z.1.trans y.1) hw).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left x.2 (Real.exp_pos 2).le).trans_eq (by ring)

#print axioms XuGap.WardAdaptive.multiplier
#print axioms XuGap.WardAdaptive.multiplier_pos
#print axioms XuGap.WardAdaptive.ratio_bucket
#print axioms XuGap.WardAdaptive.local_comparison

end XuGap.WardAdaptive
