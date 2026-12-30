import ParityRank.Original
import ParityRank.Transfer

/-! Uniform removal above a true native height without paying for pairs of centers. -/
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

include ha hm
theorem actual_upper (hv : 0 < v) :
    PairObserver.Cut (native U) (centered U m) (masks U (upper v)) v⁻¹ := by
  apply sea_cut ha hm (inv_pos.mpr hv).le
  · intro i
    simp only [Function.comp_apply,upper]
    split <;> simp
  · intro i
    simp only [Function.comp_apply,upper]
    split <;> simp
  · intro i
    simp only [Function.comp_apply,upper]
    split
    next h => rwa [← div_eq_inv_mul,one_le_div hv]
    exact mul_nonneg (inv_pos.mpr hv).le (fine_height _ _)

variable {α : Type} [Fintype α] [DecidableEq α]
theorem outside_price (hv : 0 < v) (F G A B : Matrix α (Slot n) ℂ)
    (P : Matrix α α ℂ) (hp : ‖P‖ ≤ 1) :
    ‖trace (P*(F*masks U (upper v)*centered U m*Gᴴ))‖ ≤
      transfer F G A B (centered U m) v⁻¹ :=
  high_bill _ _ _ _ _ _ (mask_center ha hm _) (actual_upper ha hm hv).high
    (actual_upper ha hm hv).upper P hp

#print axioms ParityRank.actual_upper
#print axioms ParityRank.outside_price

end ParityRank
end
