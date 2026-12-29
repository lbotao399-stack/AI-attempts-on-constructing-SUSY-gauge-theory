import MovingGram
import XuGap.Sprint07PhysicalObserver

/-! Variance of the transported path record. Every term has the
original microscopic site and its full label of transport choices. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

theorem variance_center {ι : Type*} [Fintype ι] (w : ι → ℝ) (u : ι → Fibre)
    (hw : ∑ i, w i = 1) (z : Fibre) :
    (∑ i, w i * ‖u i - z‖^2) =
      (∑ i, w i * ‖u i‖^2) - ‖∑ i, (w i : ℂ) • u i‖^2 +
        ‖(∑ i, (w i : ℂ) • u i) - z‖^2 := by
  have hi :
      RCLike.re ⟪∑ i, (w i : ℂ) • u i, z⟫_ℂ =
        ∑ i, w i * RCLike.re ⟪u i, z⟫_ℂ := by
    change (⟪∑ i, (w i : ℂ) • u i, z⟫_ℂ).re = ∑ i, w i * (⟪u i, z⟫_ℂ).re
    simp only [sum_inner, inner_smul_left, Complex.conj_ofReal, Complex.re_sum,
      Complex.re_ofReal_mul]
  simp only [norm_sub_sq (𝕜 := ℂ), hi, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib, ← sum_mul, hw, one_mul, mul_left_comm (w _) 2, ← mul_sum]
  ring

variable {n m : ℕ} {Ω : Type*} [Fintype Ω]
  (p : Site m → Site n × Ω → ℝ)
  (T : Site m → Site n × Ω → Fibre →ₗᵢ[ℂ] Fibre)

def variance (x : Fine n) (r : Site m) : ℝ :=
  (∑ a, p r a * ‖site a.1 x‖^2) -
    ‖∑ a, (p r a : ℂ) • T r a (site a.1 x)‖^2

theorem root_comparison (x : Fine n) (r : Site m) (hr : ∑ a, p r a = 1)
    (z : Fibre) :
    variance p T x r ≤ ∑ a, p r a * ‖T r a (site a.1 x) - z‖^2 := by
  rw [variance_center (p r) (fun a => T r a (site a.1 x)) hr]
  simp only [LinearIsometry.norm_map, variance]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem variance_nonneg (x : Fine n) (r : Site m) (hp : ∀ a, 0 ≤ p r a)
    (hr : ∑ a, p r a = 1) : 0 ≤ variance p T x r := by
  apply sub_nonneg.mpr
  have h := root_bound p T 1 1 x r hp hr
  simpa only [retained_site, one_pow, mul_one, Complex.ofReal_one, one_smul, one_mul] using h

theorem column_identity (b : ℝ) (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (g : Site n → ℝ) :
    b^4 * (∑ r, ∑ a, p r a * g a.1) = ∑ t, g t := by
  simp_rw [Fintype.sum_prod_type (fun a : Site n × Ω => p _ a * g a.1)]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [← sum_mul, ← mul_assoc, hc, one_mul]

theorem total_variance (b σ : ℝ)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (x : Fine n) :
    σ^2 * ‖x‖^2 - ‖retained p T b σ x‖^2 =
      σ^2 * (b^4 * ∑ r, variance p T x r) := by
  rw [site_norm, site_norm, ← column_identity p b hc (fun t => ‖site t x‖^2)]
  simp only [variance, sum_sub_distrib, mul_sub]
  congr 1
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [retained_site, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

#print axioms XuGap.MovingObserver.variance_center
#print axioms XuGap.MovingObserver.root_comparison
#print axioms XuGap.MovingObserver.variance_nonneg
#print axioms XuGap.MovingObserver.column_identity
#print axioms XuGap.MovingObserver.total_variance

end XuGap.MovingObserver
