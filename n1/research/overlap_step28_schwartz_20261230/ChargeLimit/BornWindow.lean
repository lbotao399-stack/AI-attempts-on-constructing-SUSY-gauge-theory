import ChargeLimit.BornRatio

/-! An error bar for one *summed* comparison at one scale suffices.
There is no first-column constraint in this comparison. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}

def Within (D : Data) (g : Test) (s : ℝ) (a : ℂ) :=
  ‖a * measurement D 0 1 (profile g s) - column 0 1 0 1 0 g‖ ≤ 8 * size g

lemma column_norm (hg : Free.Probe g) :
    ‖column 0 1 0 1 0 g‖ = 16 * size g := by
  rw [(column_second hg).1]
  norm_num [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (size_pos hg)]

theorem Within.bound {s : ℝ} {a : ℂ} (h : Within D g s a) (hg : Free.Probe g) :
    8 * size g ≤ ‖a‖ * ‖measurement D 0 1 (profile g s)‖ := by
  have he := norm_sub_norm_le (column 0 1 0 1 0 g)
    (a * measurement D 0 1 (profile g s))
  rw [norm_sub_rev,norm_mul,column_norm hg] at he
  unfold Within at h
  linarith

theorem Within.witness {s : ℝ} {a : ℂ} (h : Within D g s a) (hg : Free.Probe g)
    (hs : 0 < s) : Witness D (profile g s) := by
  refine ⟨profile_order hg hs,fun he => ?_⟩
  have hb := h.bound hg
  rw [he,norm_zero,mul_zero] at hb
  linarith [size_pos hg]

theorem window_eventually (hg : Free.Probe g)
    (he : Tendsto (fun n => c n * measurement D 0 1 (profile g (r n))) atTop
      (𝓝 (column 0 1 0 1 0 g))) : ∀ᶠ n in atTop, Within D g (r n) (c n) := by
  filter_upwards [(Metric.tendsto_nhds.mp he) (8 * size g)
    (mul_pos (by norm_num) (size_pos hg))] with n hn
  rw [dist_eq_norm] at hn
  exact hn.le

end ChargeLimit.Born
