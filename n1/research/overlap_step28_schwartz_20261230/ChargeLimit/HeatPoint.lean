import ChargeLimit.HeatExchange

/-! Bounded point forms from the two-sided spatially smeared estimate.
For a local j-jet bound of order N in inverse heat the resulting
operator has order N+j+3. The limit is in operator norm. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Smeared
variable {K : Flow E} (A : Smeared K) {e R r s : ℝ} {f g : Profile}

open SchwartzKernel
variable {N j : ℕ} {C : ℝ} [CompleteSpace E]

theorem estimate (hb : LocalBound A.read 1 N j C) :
    SmearEstimate A.probe N (3+j) (C * sn j unitProfile) := by
  refine ⟨mul_nonneg hb.1 (sn_nonneg _ _),?_,?_,?_⟩
  · intro e r he hr
    have hs : Inside (mollifier r) 1 :=
      (mollifier_support hr.1).trans (Metric.closedBall_subset_closedBall hr.2)
    have hn := sn_nonneg j unitProfile
    have hp := hr.1
    refine (hb.2 _ he _ hs _ (by positivity) (fun _ hn => mollifier_derivative hr hn)).trans_eq ?_
    ring
  · intro e r s he hr hs
    have hd := dist_triangle (A.probe e r) (A.mixed e r s) 0
    rw [dist_zero_right,dist_zero_right,dist_comm,add_comm] at hd
    have hm := A.mixed_norm he hs hr
    rw [A.mixed_comm he hs hr] at hm
    exact hd.trans (add_le_add hm (A.mixed_error he hr hs))
  · intro e r s he hr hs
    have hd := dist_triangle (A.probe e r) (A.mixed e r s) (A.probe e s)
    rw [dist_comm (A.probe e r) (A.mixed e r s)] at hd
    have hm := A.mixed_error he hs hr
    rw [A.mixed_comm he hs hr] at hm
    exact hd.trans (add_le_add (A.mixed_error he hr hs) hm)

def point (e : ℝ) : EndOp E := limUnder (𝓝[>] 0) (A.probe e)

theorem limit (he : Scale e) : Tendsto (A.probe e) (𝓝[>] 0) (𝓝 (A.point e)) := by
  obtain ⟨N,j,C,hb⟩ := A.bounds 1 one_pos
  obtain ⟨v,hv⟩ := (A.estimate hb).point_exists he
  rwa [point,hv.limUnder_eq]

theorem bound (hb : LocalBound A.read 1 N j C) (he : Scale e) :
    ‖A.point e‖ ≤ 2 * cost N (3+j) (C * sn j unitProfile) * e⁻¹ ^ (N+(3+j)) :=
  (A.estimate hb).point_bound he (A.limit he)

theorem rate (hb : LocalBound A.read 1 N j C) (he : Scale e) (hr : Scale r) :
    dist (A.probe e r) (A.point e) ≤ error N (3+j) (C * sn j unitProfile) e r :=
  (A.estimate hb).point_error he (A.limit he) hr

theorem power : ∃ (q : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ e, Scale e → ‖A.point e‖ ≤ B * e⁻¹ ^ q := by
  obtain ⟨N,j,C,hb⟩ := A.bounds 1 one_pos
  have hp := mul_nonneg hb.1 (sn_nonneg j unitProfile)
  exact ⟨_,_,mul_nonneg (by norm_num) (hp.trans (cost_large hp _ _)),fun _ he => A.bound hb he⟩

theorem compatibility (he : 0 < e) (hs : 0 < s) (ht : e+s ≤ 1) :
    A.point (e+s) = K.sand s 0 (A.point e) := by
  have h1 := A.limit ⟨add_pos he hs,ht⟩
  have h2 := ((K.sand_continuous s 0).tendsto _).comp (A.limit ⟨he,by linarith⟩)
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [eventually_scale] with r hr
  have h := A.move e s he hs ht _ (mollifier_compact hr.1) 0
  rwa [translate_zero] at h

end Smeared
end ChargeLimit.Heat
