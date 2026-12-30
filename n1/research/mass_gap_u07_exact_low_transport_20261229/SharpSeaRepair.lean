import XuGap.SharpSeaMark
import XuGap.SeaReplace
import XuGap.SharpLowSharp

/-!
# Charge the cost of the residual only on the low subspace

The auxiliary correction is used for a bound. It is absent from
the original output reading.
-/

noncomputable section
open LinearMap XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.Measured.Sea
open scoped Matrix
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] (U : Config n) (q : ℝ) (T : Fine n →ₗ[ℂ] Fine n)

def remedy := (hidden T).comp (project (basis U) (energy U) q)

theorem remedy_bound {δ : ℝ} (hd : 0 ≤ δ)
    (he : ∀ x, Low (basis U) (energy U) q x → ‖x - T x‖ ≤ δ * ‖x‖) (x : Fine n) :
    ‖remedy U q T x‖ ≤ δ * ‖x‖ :=
  (he _ (project_low (basis U) (energy U) q x)).trans (mul_le_mul_of_nonneg_left
    ((project_orthogonal (basis U) (energy U) q).contract x) hd)

theorem remedy_exact {t : ℝ} (ht : t ≤ q) (x : Fine n)
    (hx : kinetic U x = (t:ℂ) • x) : (T + remedy U q T) x = x := by
  have hl := project_level (kinetic_symm U) (native_eigen U) ht hx
  rw [add_apply,remedy,comp_apply,(project_fix x).mpr hl]
  exact split T x

variable {β m : ℝ} (ha : gaugeDensity β U ≠ 0) (H : Heights (square U))
    (u v : Slot n → ℂ) (fine : Bool) {t : ℝ} (ht : t ≤ q)

include ha ht in
theorem line_residual (m : ℝ) :
    marked U H u v m fine t - marked U H (pull T u) v m fine t =
      marked U H (pull (remedy U q T) u) v m fine t := by
  have hp : pull (T + remedy U q T) u - pull T u = pull (remedy U q T) u := by
    rw [pull,pull,pull,map_add,Matrix.vecMul_add,add_sub_cancel_left]
  rw [← hp,marked_left,pull_mark_left U ha H u v _ t (remedy_exact U q T ht)]

include ha ht in
theorem residual_pair (hm : 0 < m) :
    ‖marked U H u v m fine t - marked U H (pull T u) (pull T v) m fine t‖ ≤
      ‖marked U H (pull (remedy U q T) u) v m fine t‖ +
      ‖marked U H (pull (remedy U q T) v) (pull T u) m fine t‖ := by
  have h (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  refine (h _ (marked U H (pull T u) v m fine t) _).trans_eq ?_
  rw [line_residual U q T ha H u v fine ht,
      marked_skew U ha H hm (pull T u) v,
      marked_skew U ha H hm (pull T u) (pull T v),
      neg_sub_neg,norm_sub_rev (marked U H (pull T v) (pull T u) m fine t),
      line_residual U q T ha H v (pull T u) fine ht]

#print axioms XuGap.SharpLow.remedy
#print axioms XuGap.SharpLow.remedy_bound
#print axioms XuGap.SharpLow.remedy_exact
#print axioms XuGap.SharpLow.line_residual
#print axioms XuGap.SharpLow.residual_pair

end XuGap.SharpLow
