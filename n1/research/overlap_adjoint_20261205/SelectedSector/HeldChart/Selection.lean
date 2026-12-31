import HeldChart.Blocks

/-! Only the selected edges are held. Unselected Gaussian coordinates are unchanged, regardless of whether the links are near the identity. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {J ι : Type} [Fintype J] [Fintype ι] (coord : J × Fin 3 ≃ ι)

variable [DecidableEq J] (s : Finset J) (g : ℝ) (a b : J → Fin 3 → ℝ) (V : J → SU2)

def row (i : J) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  if i ∈ s then shift g (a i) (b i) (V i) else id

def active (z : ι → ℝ) : Prop :=
  ∀ i ∈ s, protectedPair (a i + g • blocks coord z i) (V i)

def factor (z : ι → ℝ) (i : J) :=
  density (a i + g • blocks coord z i) /
    density (translation (V i) (a i + g • blocks coord z i))

def slope (z : ι → ℝ) (i : J) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  if i ∈ s then fderiv ℝ (translation (V i)) (a i + g • blocks coord z i)
    else ContinuousLinearMap.id ℝ _

variable {g : ℝ} (hg : 0 < g)

omit [Fintype J] in
include hg in
theorem slope_spec (z : ι → ℝ) (i : J) :
    HasFDerivAt (row s g a b V i) (slope coord s g a V z i) (blocks coord z i) := by
  unfold row slope
  split
  · exact shift_derivative hg _ _ _ _
  exact hasFDerivAt_id _

include hg in
theorem change_diff : Differentiable ℝ (change coord (row s g a b V)) :=
  fun z => (block_diff coord _ z _ (slope_spec coord s a b V hg z)).differentiableAt

include hg in
theorem change_det (z : ι → ℝ) (h : active coord s g a V z) :
    (fderiv ℝ (change coord (row s g a b V)) z).det = ∏ i ∈ s, factor coord g a V z i := by
  rw [block_det coord _ z _ (slope_spec coord s a b V hg z)]
  refine (Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => ?_)).symm.trans ?_
  · rw [slope,if_neg hi]
    exact LinearMap.det_id
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [slope,if_pos hi]
  exact density_ratio (h i hi)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.row
#print axioms XuGap.HeldChart.active
#print axioms XuGap.HeldChart.factor
#print axioms XuGap.HeldChart.slope
#print axioms XuGap.HeldChart.slope_spec
#print axioms XuGap.HeldChart.change_diff
#print axioms XuGap.HeldChart.change_det
