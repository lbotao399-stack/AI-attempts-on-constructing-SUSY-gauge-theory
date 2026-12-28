import D4Bridge.RefinedGap
import XuGap.ActualDilatedSmoothTail

/-! A third energy seminorm controls the discarded output in operator norm.
The input bound may be different for the approximants and the limit. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}

def outputTight {I : Type*} (S : JointSpectrum H) (A : I → H →L[ℂ] H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i, ‖A i - S.cut n * A i‖ < ε

theorem third_tight {I : Type*} {A : I → H →L[ℂ] H} {K : ℝ} (hk : 0 ≤ K)
    (b : ∀ i v, ∃ u : S.resolution.smooth, (u:H) = A i v ∧
      S.resolution.pieces.p 3 u ≤ K * ‖v‖) :
    outputTight S A := by
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (2*K) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*K)
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℕ)] with n hn hnpos
  intro i
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_) hn
  intro v
  obtain ⟨u,hu,hb⟩ := b i v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,← hu]
  refine (actualCutTail_power S 1 n hnpos u).trans ?_
  rw [pow_one,add_comm (1:ℝ)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
    (by positivity)).trans_eq (by ring)

theorem output_limit {I : Type*} {A : I → H →L[ℂ] H} {B : H →L[ℂ] H} {l : Filter I}
    (a : outputTight S A) (b : outputTight S (fun _ : Unit => B))
    (h : ∀ n : ℕ, 0 < n → Tendsto (fun i => S.cut n * A i) l (𝓝 (S.cut n * B))) :
    Tendsto A l (𝓝 B) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have e : 0 < ε/3 := by positivity
  obtain ⟨n,ha,hb,hn⟩ := ((a _ e).and ((b _ e).and (eventually_gt_atTop 0))).exists
  filter_upwards [Metric.tendsto_nhds.mp (h n hn) _ e] with i hi
  rw [dist_eq_norm] at hi ⊢
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (A i) (S.cut n * A i) B
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (S.cut n * A i) (S.cut n * B) B
  rw [norm_sub_rev (S.cut n * B) B] at h₂
  linarith [ha i,hb ()]

#print axioms XuGap.NativeSchwartz.outputTight
#print axioms XuGap.NativeSchwartz.third_tight
#print axioms XuGap.NativeSchwartz.output_limit
end XuGap.NativeSchwartz
