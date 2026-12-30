import XuGap.SharpSeaMark
import XuGap.SharpSeaBounds
import XuGap.SharpSeaVariation

/-!
# One price at every level, conditional only on the input estimate

Both endpoints have the same norm budget. On success the error vanishes
through the closed threshold. At failure keep the positive mass floor.
-/

noncomputable section
open LinearMap XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.Measured.Sea
open scoped Matrix
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (hb : m ≤ 1)
    {L R : ℝ} (hl : 0 ≤ L)
    (T : Fine n →ₗ[ℂ] Fine n) (ht : ∀ x, ‖T x‖ ≤ L * ‖x‖)
    {u v : Slot n → ℂ} (hu : len u ≤ R) (hv : len v ≤ R)

def costScale (L R : ℝ) := (1+L^2)*R^2

theorem costScale_nonneg (L R : ℝ) : 0 ≤ costScale L R :=
  mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _)

include hl ht hu hv

omit [NeZero n] in
theorem cost_bound :
    len u * len v + len (pull T u) * len (pull T v) ≤ costScale L R := by
  have h := pair_bound hl (pull_bound T u hl ht) (pull_bound T v hl ht)
  rw [costScale,sq R]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hu hv (len_nonneg _) ((len_nonneg _).trans hu))
    (add_nonneg zero_le_one (sq_nonneg _)))

include ha hm hb

theorem all_levels (fine : Bool) :
    ∑ x ∈ H.points, ‖marked U H u v m fine x - marked U H (pull T u) (pull T v) m fine x‖ ≤
      m⁻¹ * costScale L R :=
  (variation_mass U ha H hm hb u v _ _ fine).trans
    (mul_le_mul_of_nonneg_left (cost_bound hl T ht hu hv) (inv_nonneg.mpr hm.le))

theorem on_complement (fine : Bool) {d : ℝ} (hd : 0 < d)
    (he : ∀ t, t ≤ d^2 → ∀ x, kinetic U x = (t:ℂ) • x → T x = x) :
    ∑ x ∈ H.points, ‖marked U H u v m fine x - marked U H (pull T u) (pull T v) m fine x‖ ≤
      d⁻¹ * costScale L R :=
  (variation_high U ha H hm hb u v _ _ fine hd (fun t h =>
    (pull_mark U ha H u v T t (he t h) hm T (he t h) fine).symm)).trans
      (mul_le_mul_of_nonneg_left (cost_bound hl T ht hu hv) (inv_nonneg.mpr hd.le))

#print axioms XuGap.SharpLow.costScale
#print axioms XuGap.SharpLow.costScale_nonneg
#print axioms XuGap.SharpLow.cost_bound
#print axioms XuGap.SharpLow.all_levels
#print axioms XuGap.SharpLow.on_complement

end XuGap.SharpLow
