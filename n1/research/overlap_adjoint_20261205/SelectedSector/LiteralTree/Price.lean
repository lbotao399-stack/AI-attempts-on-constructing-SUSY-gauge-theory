import LiteralTree.Scalar

/-! Charge both alignment errors to the connector budget and use the same containing gauge on both tree paths. -/
namespace XuGap.LiteralTree
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open ActualFiniteSU2OverlapU01
open AxialSupply (Box curvature)
open JointBox (coefficient budget)
open PatchPaths (links)
variable (step : ActualOrdinaryHistoryStep) (Cn δQ : ℝ) (hQ : 0 < δQ)
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "p" => (2*R+1 : ℕ)

def price (P : ℕ) :=
  3*(P:ℝ) + (1 + 2/((step.L:ℝ)^4*δQ))*coefficient step Cn P

variable {n : ℕ} [NeZero n] {P : ℕ} {b : Site n} {U : Config n} {g : Box P → SU2}

include hQ in
theorem price_bound (hg : links R b U g ≤ (P:ℝ) * curvature R b U P) :
    3 * links R b U g +
       (2*budget step Cn b U g + 2*JointBox.charge step Cn b U g / ((step.L:ℝ)^4*δQ)) ≤
      price step Cn δQ P * curvature R b U P := by
  have h : 0 ≤ (step.L:ℝ)^4*δQ := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hQ.le
  have hc := JointBox.charge_bound (P:=P) (g:=g) b U step Cn hg
  refine @outer (links R b U g) (JointBox.charge step Cn b U g) (budget step Cn b U g)
    (P:ℝ) (coefficient step Cn P) ((step.L:ℝ)^4*δQ) (curvature R b U P) h hg hc ?_
  unfold JointBox.charge
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg step.L)
    (PatchPaths.links_nonneg R b U g))

include hQ in
theorem inside_bound (hg : links R b U g ≤ (P:ℝ) * curvature R b U P) (hn : 0 ≤ Cn) :
    3 * links R b U g ≤ price step Cn δQ P * curvature R b U P := by
  have a : 0 ≤ (step.L:ℝ)^4*δQ := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hQ.le
  have c : 0 ≤ coefficient step Cn P := by unfold coefficient; positivity
  exact @inner (links R b U g) (P:ℝ) (coefficient step Cn P) ((step.L:ℝ)^4*δQ)
    (curvature R b U P) a c (AxialSupply.curvature_nonneg R b U P) hg

end
end XuGap.LiteralTree
#print axioms XuGap.LiteralTree.price
#print axioms XuGap.LiteralTree.price_bound
#print axioms XuGap.LiteralTree.inside_bound
