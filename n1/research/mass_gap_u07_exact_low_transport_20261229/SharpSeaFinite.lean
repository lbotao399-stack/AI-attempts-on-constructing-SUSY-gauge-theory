import XuGap.SharpSeaNear
import XuGap.SharpSeaCosts

/-!
# From an approximate identity on the whole low space to marked variation

The norm of the map alone controls the high levels. The low term
is proportional to the approximation error, even in the presence
of repeated zero modes and the fine contact.
-/

noncomputable section
open LinearMap XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.Measured.Sea
namespace XuGap.SharpLow

def nearPrice (L δ m d R : ℝ) :=
  (d⁻¹ * (1+L^2) + m⁻¹ * (δ * (1+L))) * R^2

variable {n : ℕ} [NeZero n] (U : Config n)
    {β m : ℝ} (ha : gaugeDensity β U ≠ 0) (H : Heights (square U))
    (hm : 0 < m) (hb : m ≤ 1) {δ d L R : ℝ}
    (hl : 0 ≤ L) (hd : 0 < d) (hδ : 0 ≤ δ)
    (T : Fine n →ₗ[ℂ] Fine n) (ht : ∀ x, ‖T x‖ ≤ L * ‖x‖)
    (he : ∀ x, Low (basis U) (energy U) (d^2) x → ‖x-T x‖ ≤ δ * ‖x‖)
    {u v : Slot n → ℂ} (hu : len u ≤ R) (hv : len v ≤ R)
include hl hd hδ ht he hu hv ha hm hb

theorem approx_cost (fine : Bool) :
    ∑ t ∈ H.points, ‖marked U H u v m fine t -
        marked U H (pull T u) (pull T v) m fine t‖ ≤ nearPrice L δ m d R := by
  let M := remedy U (d^2) T
  have hh := remedy_bound U (d^2) T hδ he
  have hu₁ := (pull_bound M u hδ hh).trans (mul_le_mul_of_nonneg_left hu hδ)
  have hv₁ := (pull_bound M v hδ hh).trans (mul_le_mul_of_nonneg_left hv hδ)
  have hu₂ := (pull_bound T u hl ht).trans (mul_le_mul_of_nonneg_left hu hl)
  have hr := (len_nonneg u).trans hu
  have e := add_le_add
    (mul_le_mul hu₁ hv (len_nonneg _) (mul_nonneg hδ hr))
    (mul_le_mul hv₁ hu₂ (len_nonneg _) (mul_nonneg hδ hr))
  refine (variation_near U ha H hm hb u v T fine hd).trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (cost_bound hl T ht hu hv) (inv_nonneg.mpr hd.le))
    (mul_le_mul_of_nonneg_left e (inv_nonneg.mpr hm.le))).trans_eq ?_
  unfold costScale nearPrice
  ring

#print axioms XuGap.SharpLow.nearPrice
#print axioms XuGap.SharpLow.approx_cost

end XuGap.SharpLow
