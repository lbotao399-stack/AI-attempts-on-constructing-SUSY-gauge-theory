import ExactContacts.IntegratedSlope

/-!
# Universal conversion of the insertion slope into a relative volume bound
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {m : ℝ} {x y : Point n}

def insertionCost : ℝ := 72 * (4 * (Real.exp 1 * (12 * 2)))

theorem insertionCost_ge : 1 ≤ insertionCost := by
  unfold insertionCost
  linarith only [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]

theorem slot_price (n : ℕ) [NeZero n] :
    (slotCount n:ℝ) ≤ (12*2:ℝ)^(n^4) := by
  rw [slotCount_eq,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  have k := Nat.one_le_pow 4 n NeZero.one_le
  have a : (12:ℝ) ≤ 12^(n^4) := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 12) k
  exact mul_le_mul a (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity) (by positivity)

theorem price_scale (n : ℕ) [NeZero n] (p : 0 ≤ m) :
    72^(n^4) * (4 * (Real.exp 1 * ↑(slotCount n) * m)) ≤ insertionCost^(n^4) * m := by
  have k := Nat.one_le_pow 4 n NeZero.one_le
  have z (x : ℝ) (e : 1 ≤ x) : x ≤ x^(n^4) := by simpa using pow_le_pow_right₀ e k
  rw [insertionCost,mul_pow,mul_pow 4,mul_pow (Real.exp 1),←mul_assoc 4,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (z 4 (by norm_num)) (mul_le_mul (z _ (Real.one_le_exp (by norm_num)))
      (slot_price _) (by positivity) (by positivity)) (by positivity) (by positivity))
    (by positivity)) p

theorem price_vac (n : ℕ) [NeZero n] (p : 0 ≤ m) :
    Real.exp 1 * ↑(slotCount n) * m ≤ insertionCost^(n^4) * m := by
  refine le_trans ?_ (price_scale n p)
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

theorem relative_slope {G Z D : ℝ} {v : ℕ} (p : 0 ≤ G) (k : 0 ≤ m)
    (a : G ≤ K^v * Z) (b : D ≤ insertionCost^v * m) :
    G * D ≤ (insertionCost*K)^v * m * Z := by
  have u := zero_lt_one.trans_le insertionCost_ge
  refine ((mul_le_mul_of_nonneg_left b p).trans
    (mul_le_mul_of_nonneg_right a (by positivity))).trans_eq ?_
  rw [mul_pow]
  ring

end ExactContacts.Radial
