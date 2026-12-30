import SoftRank.Tangent
import SoftRank.Aperture
import XuGap.WardGramShifted

/-! An upper comparison at a small auxiliary threshold on the massless law. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}

def chargeCost (n : ℕ) (s : ℝ) := Real.exp ((Fintype.card (Slot n):ℝ)*s^2/4)

theorem chargeCost_pos (n : ℕ) (s : ℝ) : 0 < chargeCost n s := Real.exp_pos _

theorem tiny_mass (s : ℝ) : 0 ≤ testMass 0 s ∧ testMass 0 s ≤ 1 ∧
    s^2*(1-testMass 0 s ^ 2) = testMass 0 s ^ 2 := by
  have e := testMass_eq 0 s
  have h : 0 ≤ testMass 0 s := Real.sqrt_nonneg _
  have a : 0 < 1-testMass 0 s ^ 2 := pos_of_mul_pos_right
    (show 0 < (1+s^2)*(1-testMass 0 s ^ 2) by rw [e]; norm_num) (by positivity)
  exact ⟨h,by nlinarith,by linarith⟩

theorem charge_bound (n : ℕ) (s : ℝ) (p : ℕ) :
    ∏ _i : Slot n, (1+s^2)^p ≤ (chargeCost n s)^(4*p) := by
  rw [prod_const,card_univ]
  have h : 1+s^2 ≤ Real.exp (s^2) := by simpa [add_comm] using Real.add_one_le_exp (s^2)
  refine (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) h p) (Fintype.card (Slot n))).trans_eq ?_
  rw [chargeCost,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem tiny_factor (s : ℝ) (hp : 0 < p) {d : ℝ} (hd : 0 ≤ d) :
    lift 0 s p d ≤ (1+s^2)^p * lift (testMass 0 s) 0 p d := by
  rw [base_lift hp,← mul_pow,raised,← lift_power (tiny_mass s).2.2,
    lift,raised,zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul,zero_add,pow_mul]
  exact pow_add_pow_le hd (sq_nonneg _) hp.ne'

#print axioms SoftRank.chargeCost
#print axioms SoftRank.chargeCost_pos
#print axioms SoftRank.tiny_mass
#print axioms SoftRank.charge_bound
#print axioms SoftRank.tiny_factor

end SoftRank
end
