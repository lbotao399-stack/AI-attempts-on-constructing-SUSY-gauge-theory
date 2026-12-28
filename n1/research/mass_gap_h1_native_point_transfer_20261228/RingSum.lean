import D4Bridge.RingBounds

/-! A two-sided dyadic sum with an explicit order-one cost. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {F : Filter I} {A : I → Momentum → Y} {E : ℝ}
    (T : ∀ i, TransferBand E (A i)) (a : ∀ i, RegularBand (A i))

include T a in
theorem ring_sum {B : ℝ} (hB : 0 ≤ B) (b : RingBounds F A B)
    (z : CenterSmall F A) (f : SpaceTest) :
    ∀ᶠ i in F, ‖∫ x, f x • A i x‖ ≤
      2*((∫ x, ‖f x‖)*B + sixMass f*B + 1) := by
  have hp : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
  apply two_ends (F := F) (fun r i => onRing (T i) f centerTest.test (r^2))
    (fun i => ∫ x, f x • A i x) (mul_nonneg hp hB) (mul_nonneg (six_nonneg f) hB)
    (rings_below T a b f) (rings_above T a hB b f)
  · obtain ⟨k,hk⟩ := z (1/((∫ x, ‖f x‖)+1)) (by positivity)
    refine ⟨k,?_⟩
    filter_upwards [hk] with i hi
    refine (ring_cost _ _ _ _).trans ((mul_le_mul_of_nonneg_left hi hp).trans ?_)
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt E (by norm_num : (1:ℝ) < 2)
    refine ⟨k,Eventually.of_forall fun i => ?_⟩
    have hu : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    rw [ring_plateau _ (a i) f (by positivity) (by nlinarith),sub_self,norm_zero]
    norm_num

include T a in
theorem linear_sum {C : ℝ} (hC : 0 ≤ C) (he : 0 ≤ E)
    (b : RingBounds F A (C*(1+E))) (z : CenterSmall F A) (f : SpaceTest) :
    ∀ᶠ i in F, ‖∫ x, f x • A i x‖ ≤
      2*((∫ x, ‖f x‖)*C + sixMass f*C + 1)*(1+E) := by
  filter_upwards [ring_sum T a (by positivity) b z f] with i hi
  linarith

#print axioms XuGap.NativeSchwartz.ring_sum
#print axioms XuGap.NativeSchwartz.linear_sum
end XuGap.NativeSchwartz
