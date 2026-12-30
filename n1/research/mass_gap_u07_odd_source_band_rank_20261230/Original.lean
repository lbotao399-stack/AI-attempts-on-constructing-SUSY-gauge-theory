import ParityRank.Slice

/-! All inputs to the low part of the trace estimate at the actual native cutoff. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n] {β m u v : ℝ} {U : Config n}
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {α : Type} [Fintype α]
  (F G : Matrix α (Slot n) ℂ) (hf : F*chir = -F) (hg : chir*Gᴴ = Gᴴ)
include ha hm

theorem mask_center (f : ℝ → ℝ) :
    masks U f * centered U m = centered U m * masks U f :=
  multiplier (native U) _ (sea_commutes ha hm) _

theorem skew_factor (hu : u ≤ 1/2) :
    (2:ℂ) • (centered U m * kinetic (masks U (reciprocal u)) (overlap U) *
       (centered U m)ᴴ) =
      masks U (inside u) * centered U m - masks U (inside u) * (centered U m)ᴴ := by
  have h := center_left β m U ha hm
  rw [fine_mass U m] at h
  exact antisymmetric_part h (sea_mirror ha hm) (support_metric ha hu)
    (mask_center ha hm _) (mask_center ha hm _)

include hf hg in
theorem actual_cut (hp : 0 ≤ u) (hu : u ≤ 1/2) (hv : u ≤ v) :
    Cut F G (centered U m) (masks U (inside u)) (masks U (interval u v))
      (masks U (upper v)) (kinetic (masks U (reciprocal u)) (overlap U)) (2*u) :=
  ⟨split_masks (native U) (level U) hv,
    off_diagonal _ _ (skew_factor ha hm hu) (adj_center ha hm) (mask_chir ha _) hf hg,
    small_kinetic ha hu hp⟩

#print axioms ParityRank.mask_center
#print axioms ParityRank.skew_factor
#print axioms ParityRank.actual_cut

end ParityRank
end
