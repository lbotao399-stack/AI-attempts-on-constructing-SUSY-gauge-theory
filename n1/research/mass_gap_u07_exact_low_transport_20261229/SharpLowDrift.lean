import XuGap.SharpLowStability
import XuGap.SharpLowNative

/-!
# Stability on actual AP links

H is the comparison height and h the requested height. K is needed
only for the low response of the reference observer. Singular values
in unrelated output directions may vanish.
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    (U V : Config n) (B A : Fine n →ₗ[ℂ] Y)
    {h H K c d r : ℝ} (hh : 0 ≤ h) (hH : 0 < H)
    (hc : 0 ≤ c) (hk : 0 ≤ K) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (ha : ∀ y, ‖project (basis V) (energy V) (H^2) y‖ ≤ c*‖y‖ + K*‖A y‖)
    (hb : ∀ y, B y = 0 → ‖A y - B y‖ ≤ r * ‖y‖)
    (hu : ∀ x, Low (basis U) (energy U) (h^2) x →
      ‖dirac V x - dirac U x‖ ≤ d * ‖x‖)

include hh hH hc hk hd hr ha hb hu

theorem stability :
    Visible U B (h^2) (c + K*r + (d+h)/H) := by
  intro x hx
  have hv : ‖dirac V x‖ ≤ (d+h) * ‖x‖ := by
    have he := norm_sub_le (dirac V x - dirac U x) (-dirac U x)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at he
    rw [add_mul]
    exact he.trans (add_le_add (hu x hx) (low_norm (basis U) (energy U) (dirac U)
      (native_eigen U) hh hx))
  have hle := leak (basis V) (energy V) (dirac V) (native_eigen V) hH (add_nonneg hd hh) hv
  have hp (y : Fine n) (hy : retainedSpace B y = 0) :
      ‖project (basis V) (energy V) (H^2) y‖ ≤ (c+K*r) * ‖y‖ := by
    have h0 := (retained_null B y).mp hy
    have h1 := hb y h0
    rw [h0,sub_zero] at h1
    rw [add_mul,mul_assoc]
    exact (ha y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hk))
  have he := on_buffer (basis V) (energy V) (retained_orthogonal B)
    (add_nonneg hc (mul_nonneg hk hr)) hp hle
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

#print axioms XuGap.SharpLow.stability

end XuGap.SharpLow
