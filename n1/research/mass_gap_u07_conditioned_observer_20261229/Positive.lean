import PairObserver.Spectrum
import SeaCentered

/-! Native cut and kinetic norm in the same admitted sea, without changing the physical mass. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)

include ha hm

theorem sea_mirror :
    centered U m + (centered U m)ᴴ = (2 * (m:ℂ)) • (centered U m * (centered U m)ᴴ) := by
  have e := center_positive β m U ha hm
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat] at e
  exact e

theorem sea_cost : ‖overlap U * centered U m‖ ≤ 1 := by
  apply native_price (fine_circle ha) _ (sea_mirror ha hm)
  rw [← fine_mass]
  exact center_right β m U ha hm

theorem sea_commutes (i : Bands U) :
    (native U).P i * centered U m = centered U m * (native U).P i := by
  change heightProjection U i.val * centered U m = centered U m * heightProjection U i.val
  unfold centered
  have a : heightProjection U i.val * (1-overlap U) = (1-overlap U) * heightProjection U i.val := by
    rw [Matrix.mul_sub,Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,fine_commute ha]
  rw [← Matrix.mul_assoc,a,Matrix.mul_assoc,projection_inverse β m U ha hm, ← Matrix.mul_assoc]

theorem sea_cut {f : Bands U → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ 1) (hc : ∀ i, f i ≤ u * level U i) :
    Cut (native U) (centered U m) (diagonal (native U) f) u :=
  kinetic_cut (native U) (actual_kinetic U) (fun i => fine_commute ha i.val)
    (sea_commutes ha hm) (sea_cost ha hm) hu hf hb hc

theorem sea_clip {u : ℝ} (hu : 0 ≤ u) :
    Cut (native U) (centered U m) (diagonal (native U) (clipped u (level U))) u :=
  clipped_cut (native U) (actual_kinetic U) (fun i => fine_commute ha i.val)
    (sea_commutes ha hm) (sea_cost ha hm) hu (fine_height U)

#print axioms PairObserver.sea_mirror
#print axioms PairObserver.sea_cost
#print axioms PairObserver.sea_commutes
#print axioms PairObserver.sea_cut
#print axioms PairObserver.sea_clip

end PairObserver
end
