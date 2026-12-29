import ResidualLaw.SeaSpectrum
import XuGap.ActualU2ChargeOrientation

/-! Compare two sea masses on the original collar. The lower mass
can vanish, including on a sector where the vacuum coefficient is zero. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2ChargeOrientation
set_option maxHeartbeats 2200000
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)

theorem sea_det_mono (h : gaugeDensity β U ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖(massive U s).det‖ ≤ ‖(massive U t).det‖ := by
  obtain ⟨a,ha,eq⟩ := sea_product β U h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [eq,eq]
  refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
  · exact add_nonneg (ha i).1 (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (ha i).2))
  · exact add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
      (sub_nonneg.mpr (ha i).2)) _

theorem sea_vacuum_norm (h : gaugeDensity β U ≠ 0) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    ‖vacuum U s‖ ≤ ‖vacuum U t‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_pow,← norm_pow,sea_square β U h s hs (hst.trans ht),
    sea_square β U h t (hs.trans_le hst) ht,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (sea_det_mono β U h hs.le hst) (norm_nonneg _)

theorem sea_vacuum_zero (h : gaugeDensity β U ≠ 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖vacuum U 0‖ ≤ ‖vacuum U t‖ := by
  have cont : Tendsto (fun s : ℝ => ‖vacuum U s‖) (𝓝[>] 0) (𝓝 ‖vacuum U 0‖) :=
    ((vacuum_mass_continuous U).norm.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto cont
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with s hs hst
  exact sea_vacuum_norm β U h hs hst.le ht1

theorem sea_vacuum_real (g : Geometry) (b : ℝ) (V : Config g.n) (h : gaugeDensity b V ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : ‖vacuum V s‖ = (vacuum V s).re := by
  have nn : 0 ≤ (vacuum V s).re := by
    rcases hs.eq_or_lt with rfl|hp
    · exact actual_pointwise_massless_nonnegative g b V h
    · exact (actual_pointwise_massive_positive g b V h s hp hs1).le
  have e : ((vacuum V s).re : ℂ) = vacuum V s :=
    Complex.ext rfl (vacuum_im_zero b V h s).symm
  exact (congrArg norm e).symm.trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn])

theorem sea_vacuum_mono (g : Geometry) (b : ℝ) (V : Config g.n) (h : gaugeDensity b V ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : (vacuum V s).re ≤ (vacuum V t).re := by
  rw [← sea_vacuum_real g b V h hs (hst.trans ht),← sea_vacuum_real g b V h (hs.trans hst) ht]
  rcases hs.eq_or_lt with rfl|hp
  · rcases hst.eq_or_lt with rfl|hp
    · exact le_rfl
    · exact sea_vacuum_zero b V h hp ht
  · exact sea_vacuum_norm b V h hp hst ht

#print axioms XuGap.sea_det_mono
#print axioms XuGap.sea_vacuum_norm
#print axioms XuGap.sea_vacuum_zero
#print axioms XuGap.sea_vacuum_real
#print axioms XuGap.sea_vacuum_mono
end XuGap
