import D4Bridge.RingBounds
import XuGap.Interpolation

/-! A pointwise vanishing central mode and the coarse shell estimate
give a small central cutoff at fixed outer energy. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {F : Filter I} {A : I → Momentum → Y} {E : ℝ}
    (T : ∀ i, TransferBand E (A i)) (a : ∀ i, RegularBand (A i))

def deepRead (A : Momentum → Y) (k : ℕ) :=
  shellRead centerTest.test (((1/2:ℝ)^k)^2) A

def CoarseRings (F : Filter I) (A : I → Momentum → Y) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in F, Tendsto (deepRead (A i)) atTop (𝓝 0) ∧
    ∀ k : ℕ, ‖shellRead centerRing.test (((1/2:ℝ)^k)^2) (A i)‖ ≤ B*(1/2:ℝ)^(3*k)

include T in
theorem shrink_cost (i : I) {B : ℝ} (hB : 0 ≤ B)
    (z : Tendsto (deepRead (A i)) atTop (𝓝 0))
    (b : ∀ k : ℕ, ‖shellRead centerRing.test (((1/2:ℝ)^k)^2) (A i)‖ ≤ B*(1/2:ℝ)^(3*k))
    (m : ℕ) : ‖deepRead (A i) m‖ ≤ 8/7 * B * (1/2:ℝ)^(3*m) := by
  apply low_shell_sum _ hB _ z m
  intro k
  have e : ((1/2:ℝ)^(k+1))^2 = ((1/2:ℝ)^k)^2 / 4 := by rw [pow_succ]; ring
  unfold deepRead
  rw [e,(T i).step]
  exact b k

include T in
theorem coarse_center (b : CoarseRings F A) : CenterSmall F A := by
  obtain ⟨B,hB,hb⟩ := b
  intro ε hε
  have ht : Tendsto (fun m : ℕ => 8/7 * B * (1/2:ℝ)^(3*m)) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ ((1/2:ℝ)^3))
        (by norm_num)).const_mul (8/7 * B)
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨m,?_⟩
  filter_upwards [hb] with i hi
  exact (shrink_cost T i hB hi.1 hi.2 m).trans hm.le

#print axioms XuGap.NativeSchwartz.deepRead
#print axioms XuGap.NativeSchwartz.CoarseRings
#print axioms XuGap.NativeSchwartz.shrink_cost
#print axioms XuGap.NativeSchwartz.coarse_center
end XuGap.NativeSchwartz
