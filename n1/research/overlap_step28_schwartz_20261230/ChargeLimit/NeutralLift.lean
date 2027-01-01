import ChargeLimit.NeutralPair
import ChargeLimit.MassPressure

/-! Compare the physical mass interpolation with the quadratic Taylor
lower bound in the additive mass. The pressure term survives in order two. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open ScalarMass (term)
open Sector (index)

open MeasureTheory Filter
open Minor (fermionic)
open ScalarMass (term_nonneg term_integrable)

open ScalarMass (mass source low)
open Pressure (rate)
variable {z x y s : ℝ}

def second (m : ℕ) : ℝ := (m:ℝ)*(m-1)/2

lemma binomial (m : ℕ) (hz : 0 ≤ z) :
    1 + (m:ℝ)*z + second m*z^2 ≤ (1+z)^m := by
  induction m with
  | zero => simp [second]
  | succ m ih =>
    have hs : 0 ≤ second m := by
      cases m <;> simp [second]
      positivity
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    have := mul_nonneg hs (pow_nonneg hz 3)
    unfold second at *
    push_cast
    linarith

lemma reserve (m : ℕ) (hm : 2 ≤ m) (hz : 0 ≤ z) :
    z^2 ≤ (1+z)^m * (mass z)^2 := by
  have he : z^2 = (1+z)^2 * (mass z)^2 := by
    rw [ScalarMass.mass,div_pow,mul_div_cancel₀ _ (by positivity)]
  exact he.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hm)
    (sq_nonneg _))

theorem second_bound (m : ℕ) (hm : 2 ≤ m) (hz : 0 ≤ z) (hs : 0 ≤ s) :
    1 + (m:ℝ)*z + (second m + s)*z^2 ≤ (1+z)^m * Real.exp ((mass z)^2 * s) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((mass z)^2*s))
    (pow_nonneg (by linarith : 0 ≤ 1+z) m)
  linarith only [h,binomial m hz,mul_le_mul_of_nonneg_right (reserve m hm hz) hs]

end ChargeLimit.Neutral
