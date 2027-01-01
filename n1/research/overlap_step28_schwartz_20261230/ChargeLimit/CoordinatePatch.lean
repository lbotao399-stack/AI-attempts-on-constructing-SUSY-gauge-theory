import ChargeLimit.CoordinateLog

/-! Single-link estimates shared by all volumes. The input distance is the operator chord used by the article. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)

structure Patch (r : ℝ) where
  width : ℝ
  pos : 0 < width
  C : ℝ
  large : 0 < C
  read : ∀ g : SU2, chord g < width →
    link (log g) = g ∧ ‖log g‖ ≤ r ∧ ‖log g‖ ≤ C * chord g

lemma small (hr : 0 < r) : ∀ᶠ g in 𝓝 (1:SU2), ‖log g‖ ≤ r := by
  have he : ‖log 1‖ < r := by rwa [log_one,norm_zero]
  exact (continuous.norm.eventually (gt_mem_nhds he)).mono fun _ h => h.le

theorem patch (hr : 0 < r) : Nonempty (Patch r) := by
  obtain ⟨C,hC,h⟩ := (ambient_smooth.differentiableAt (by simp)).isBigO_sub.exists_pos
  have he : ∀ᶠ g in 𝓝 (1:SU2), ‖log g‖ ≤ C * chord g := by
    have ht : Tendsto (fun g : SU2 => g.val) (𝓝 1) (𝓝 (1:Mat)) :=
      continuous_subtype_val.tendsto _
    filter_upwards [ht.eventually h.bound] with g hg
    have h0 : ambient 1 = 0 := log_one
    rw [h0,sub_zero] at hg
    exact hg
  obtain ⟨d,hd,hg⟩ := Metric.mem_nhds_iff.mp (link_read.and ((small hr).and he))
  refine ⟨⟨d,hd,C,hC,fun g h => hg ?_⟩⟩
  rw [mem_ball]
  change dist g.val (1:Mat) < d
  rw [dist_eq_norm]
  exact h

lemma small_param : ∃ a : ℝ, 0 < a ∧ ∀ v : Vec, ‖v‖ ≤ a → log (link v) = v := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp read_link
  refine ⟨d/2,half_pos hd,fun v hv => h ?_⟩
  rw [mem_ball,dist_zero_right]
  exact hv.trans_lt (half_lt_self hd)

end Coordinates

end ChargeLimit.Chart
