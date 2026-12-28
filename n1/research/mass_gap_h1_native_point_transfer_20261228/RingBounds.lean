import D4Bridge.SixthTest

/-! Only finitely many transfer scales enter each estimate after
fixing the outer cutoff. The index sets for the scales may differ. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {F : Filter I} {A : I → Momentum → Y} {E : ℝ}
    (T : ∀ i, TransferBand E (A i)) (a : ∀ i, RegularBand (A i))

def RingBounds (F : Filter I) (A : I → Momentum → Y) (B : ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ i in F,
    ‖shellRead centerRing.test (r^2) (A i)‖ ≤ B*r) ∧
  (∀ s : ℝ, 1 ≤ s → ∀ᶠ i in F,
    ‖shellRead dividedRing.test s (A i)‖ ≤ B*s^5)

/-- The central cutoff can be made small at a fixed outer energy,
with no rate uniform in that energy. -/
def CenterSmall (F : Filter I) (A : I → Momentum → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ i in F,
    ‖shellRead centerTest.test (((1/2:ℝ)^k)^2) (A i)‖ ≤ ε

variable {B : ℝ} (hB : 0 ≤ B) (b : RingBounds F A B)

include a b in
theorem rings_below (f : SpaceTest) (k : ℕ) :
    ∀ᶠ i in F,
      ‖onRing (T i) f centerTest.test (((1/2:ℝ)^k)^2) -
        onRing (T i) f centerTest.test (((1/2:ℝ)^(k+1))^2)‖ ≤
      (∫ x, ‖f x‖) * B * (1/2:ℝ)^k := by
  filter_upwards [b.1 ((1/2:ℝ)^k) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))] with i hi
  have e : ((1/2:ℝ)^(k+1))^2 = ((1/2:ℝ)^k)^2 / 4 := by rw [pow_succ]; ring
  rw [e,ring_step (T i) (a i),mul_assoc]
  exact (ring_cost _ _ _ _).trans (mul_le_mul_of_nonneg_left hi
    (integral_nonneg fun _ => norm_nonneg _))

include a b hB in
theorem rings_above (f : SpaceTest) (k : ℕ) :
    ∀ᶠ i in F,
      ‖onRing (T i) f centerTest.test ((2^(k+1):ℝ)^2) -
        onRing (T i) f centerTest.test ((2^k:ℝ)^2)‖ ≤
      sixMass f * B * (1/2:ℝ)^k := by
  let s := (2^(k+1):ℝ)^2
  have hs : 1 ≤ s := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h : 0 < s := by linarith
  filter_upwards [b.2 s hs] with i hi
  have e : (2^k:ℝ)^2 = s/4 := by dsimp [s]; rw [pow_succ]; ring
  rw [e,ring_step (T i) (a i)]
  have hr : 1 ≤ s * (1/2:ℝ)^k := by
    have hu : (2:ℝ)^k ≤ s := by
      have hv : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      dsimp [s]
      rw [pow_succ (2:ℝ) k]
      nlinarith
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact hu
  apply le_of_mul_le_mul_left _ (pow_pos h 6)
  calc
    _ ≤ sixMass f * ‖shellRead dividedRing.test s (A i)‖ := six_cost _ (a i) _ h
    _ ≤ sixMass f * (B*s^5) := mul_le_mul_of_nonneg_left hi (six_nonneg f)
    _ ≤ sixMass f * (B*s^5) * (s * (1/2:ℝ)^k) :=
      le_mul_of_one_le_right (mul_nonneg (six_nonneg f) (by positivity)) hr
    _ = _ := by ring

#print axioms XuGap.NativeSchwartz.RingBounds
#print axioms XuGap.NativeSchwartz.CenterSmall
#print axioms XuGap.NativeSchwartz.rings_below
#print axioms XuGap.NativeSchwartz.rings_above
end XuGap.NativeSchwartz
