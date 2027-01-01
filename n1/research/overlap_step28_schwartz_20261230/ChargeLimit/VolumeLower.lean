import ChargeLimit.VolumeUpper

/-! A positive fraction of group centers carries a full coordinate ball. No differentiation of Haar measure is used. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

namespace Volume
open Tree (Vec)
open Chart (link)
open Chart.Coordinates (log link_continuous)
variable {a b J K : ℝ}

open Chart.Coordinates (bounded patch)

theorem cubic_lower : ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ d →
    c * r^3 ≤ mass r := by
  obtain ⟨P⟩ := patch (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨K,hk,h⟩ := bounded 1
  have hp := mass_pos P.pos
  refine ⟨K/2,mass P.width/K^3,half_pos hk,by positivity,fun r hr hd => ?_⟩
  have hi (g : SU2) (hg : g ∈ cap P.width) :
      ball (log g) (r/K) ⊆ sectionAt 1 r g := by
    obtain ⟨he,hg',_⟩ := P.read _ hg
    intro v hv
    rw [mem_ball,dist_eq_norm,lt_div_iff₀ hk] at hv
    have hu : ‖v-log g‖ < 1/2 := by
      apply lt_of_mul_lt_mul_right _ hk.le
      linarith
    have ht : ‖v‖ < 1 := by linarith only [norm_le_norm_sub_add v (log g),hu,hg']
    refine ⟨?_,by rwa [mem_ball,dist_zero_right]⟩
    have hh := h v (log g) ht.le (by linarith)
    rw [he,norm_sub_rev] at hh
    change ‖g.val - (link v).val‖ < r
    exact hh.trans_lt (by rwa [mul_comm])
  have ho := lower_mass one_pos (div_pos hr hk) hi
  rw [div_pow,one_pow,mul_one] at ho
  exact le_trans (le_of_eq (by ring)) ho

theorem cubic_mass : ∃ d l u : ℝ, 0 < d ∧ 0 < l ∧ 0 < u ∧ ∀ r : ℝ, 0 < r → r ≤ d →
    l * r^3 ≤ mass r ∧ mass r ≤ u * r^3 := by
  obtain ⟨a,l,ha,hl,h₁⟩ := cubic_lower
  obtain ⟨b,u,hb,hu,h₂⟩ := cubic_upper
  exact ⟨min a b,l,u,lt_min ha hb,hl,hu,fun r hr h =>
    ⟨h₁ r hr (h.trans (min_le_left _ _)),h₂ r hr (h.trans (min_le_right _ _))⟩⟩

end Volume

end ChargeLimit.Gibbs
