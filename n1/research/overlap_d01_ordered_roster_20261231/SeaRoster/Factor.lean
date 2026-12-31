import SeaRoster.Unspent

/-! Pay for a single Pfaffian by the injection, without a division on kernel fields. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
include a in
theorem spare_four (p : Profile U k) (m : ℝ) :
    spare p m ^ 4 = ∏ j ∈ free p, level (energyEigen U j) m := by
  unfold spare
  rw [show 4 = 2 * 2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.prod_nonneg (fun i _ =>
      level_nn (energy_range U a i).1 (energy_range U a i).2 m))]

include ax in
theorem factor (p : Profile U k) (fit : Fits p) (hx : 0 ≤ (vacuum U x).re) :
    spare p x * toll p x = (vacuum U x).re := by
  apply (pow_left_inj₀ (mul_nonneg (spare_nn p x) (toll_pos ax p).le) hx
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,spare_four ax.1,all_masses U ax.1,free,dif_pos fit]
  refine Eq.trans ?_ (Finset.prod_sdiff (Finset.subset_univ
    (Finset.univ.image fit.choose)) (f:=fun j => level (energyEigen U j) x))
  congr 1
  rw [Finset.prod_image (fun _ _ _ _ z => fit.choose.injective z),toll,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [fit.choose_spec i,show 4 = 2 * 2 from rfl,pow_mul,root_sq,SeaFour.radius_sq ax,cost_eq]

include a in
theorem missed (p : Profile U k) {j : Slot n} (unused : j ∈ free p)
    (zero : energyEigen U j = 0) : spare p 0 = 0 := by
  apply (pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0)).mp
  rw [spare_four a]
  exact Finset.prod_eq_zero unused (by simp [zero,level])

#print axioms XuGap.SeaRoster.spare_four
#print axioms XuGap.SeaRoster.factor
#print axioms XuGap.SeaRoster.missed

end XuGap.SeaRoster
