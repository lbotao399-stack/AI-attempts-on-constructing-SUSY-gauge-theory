import ColumnWeights.Move

/-! Each frozen offset starts with the rate at its own endpoint. Move it to the retained row before summing the products. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt)
open WickJets (priced)
open LocalRows (tau tau_nn)
open SourceWeights (Estimates charge pullPrice pullRate transportRate faceSite bondSite)
open AxialCopies (Geometry Squares cell center root)
open PatchGap (Label Plaquette potential Data rows)
open PhysicalWindows (Coordinate parents keep held)
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P B₀ M l m : ℕ} [NeZero l] [NeZero m]
    {t D A B W ρ Z k α β γ : ℝ} {f g : E → ℝ}

open Sprint19 (Rows Windows)
open PhysicalWindows (distance activeSet)
open SourceWeights (shiftCost moment)
variable {F : Type} [Fintype F] {o : ActualNativeFaceSelectorBall851.Site m} {x : E}
    {V : E → Rows (Coordinate (l*m)) F} {a : F → Coordinate (l*m)}
    {J : F → Coordinate (l*m) → ℝ} {T R C : ℝ}

open WindowJets (rowWeight)
variable (q : Weighted N P o x t D V a J T)
    (prices : Prices (distance l m (center l)) ρ a J R C) (hρ : 0 < ρ)

variable {fixed : Finset (Link (l*m))} {offset : E → Coordinate (l*m) → ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ B)
    (v : ∀ z ∈ activeSet fixed, priced N x (α*tau P o (project z)) (t*B) (fun w => offset w z))

omit [Fintype F] in
include q hρ ha v in
theorem frozen_product (r : F) (z : Coordinate (l*m)) (hz : z ∈ activeSet fixed) :
    priced N x ((D+α)*tau P o (project (a r)))
      (t*(rowWeight (distance l m (center l)) ρ a J r z * (moment ρ (P*N)*B)))
      (fun w => (V w).L r z * offset w z) := by
  have m := KernelJets.multiply (q.linear r z).plain (move_source hρ ha (v z hz) (a r))
  rw [add_mul]
  refine KernelJets.relax m
    (add_nonneg (mul_nonneg q.rate tau_nn) (mul_nonneg ha tau_nn)) le_rfl
    ((norm_nonneg _).trans (WindowJets.cost m)) ?_
  unfold rowWeight
  exact le_of_eq (by ring)

include q prices hρ ha hb v in
theorem frozen_sum (r : F) :
    priced N x ((D+α)*tau P o (project (a r))) (t*(R*(moment ρ (P*N)*B)))
      (fun w => ∑ z ∈ activeSet fixed, (V w).L r z * offset w z) := by
  have n := mul_nonneg (SourceWeights.moment_nn hρ (P*N)) hb
  simp_rw [← Finset.sum_coe_sort (activeSet fixed)]
  refine WindowJets.finite _ (fun z => frozen_product q hρ ha v r z.val z.property) q.pos.le
    (mul_nonneg (add_nonneg q.rate ha) tau_nn) (fun z => mul_nonneg (prices.point r z.val) n) ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ n
  rw [Finset.sum_coe_sort (activeSet fixed) (rowWeight (distance l m (center l)) ρ a J r)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun z _ _ => prices.point r z)).trans (prices.row r)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.frozen_product
#print axioms XuGap.ColumnWeights.frozen_sum
