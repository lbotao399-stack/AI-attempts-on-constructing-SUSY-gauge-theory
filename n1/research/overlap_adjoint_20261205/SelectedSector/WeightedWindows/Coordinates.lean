import WeightedWindows.Estimates
import ColumnWeights.Physical

/-! The actual positive-link anchor supplies the weight and the physical metric. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

variable {σ : ℝ}

open ActualFiniteSU2OverlapU01
open AxialCopies (center)
open PhysicalWindows (Coordinate distance)
open SourceWeights (moment shiftCost)
open ColumnWeights (project)
open LocalRows (tau tau_nn)

theorem physical_travel {l m : ℕ} [NeZero l] [NeZero m] (hs : 0 < σ)
    (N p : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) :
    Travel N (fun z : Coordinate (l*m) => tau p o (project z))
      (toll (distance l m (center l)) σ (moment σ (p*N))) := by
  refine ⟨fun _ => tau_nn,fun i j => SourceWeights.shift_one.trans
    (ColumnWeights.relocation hs N p i j),?_⟩
  intro i j k hk
  have b := SourceWeights.weight_move (o := o) (P := p) (b := project j) (y := project i)
  refine (pow_le_pow_left₀ tau_nn b k).trans ?_
  rw [mul_pow,← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg tau_nn _)
  exact (pow_le_pow_right₀ (le_add_of_nonneg_right (SourceWeights.dist_nn _ _))
    (Nat.mul_le_mul_left p hk)).trans (ColumnWeights.relocation hs N p i j)

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.physical_travel
