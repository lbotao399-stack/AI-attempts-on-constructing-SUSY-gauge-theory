import ColumnWeights.Hold

/-! At a frozen link the copied field moves only with its own coarse crossing. The smooth frozen logarithm therefore inherits this endpoint weight for every original group input. -/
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

open FrozenLog (Profile offset)
open scoped Matrix.Norms.Operator
variable (χ : Profile) (U : Config (l*m)) (Y : Config m)
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {c₀ : ℝ}
    (hc : 0 < c₀) (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W)
    (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

def frozenRate (N : ℕ) (W : ℝ) := FrozenLog.slope N * (LocalRows.linkCost N*W)

include hw in
theorem frozen_nonnegative (N : ℕ) : 0 ≤ frozenRate N W :=
  mul_nonneg (FrozenLog.slope_nn _) (mul_nonneg
    ((by norm_num : (0:ℝ) ≤ 2).trans (LocalRows.link_large _)) hw)

include hc ht lt hw le in
theorem frozen_price (N : ℕ) (z : Coordinate (l*m)) :
    priced N (0:E) (frozenRate N W*tau P o (project z)) (t*FrozenLog.cost χ N hc)
      (fun w => offset χ U Y L c₀ t w z) := by
  have u := LocalRows.copied_jet (e := z.1) N Y ht.le lt
    (mul_nonneg hw tau_nn) (le (AxialCopies.bond l m z.1))
  have h := mul_nonneg u.nn (mul_nonneg hw (tau_nn (P := P) (o := o) (z := project z)))
  rw [frozenRate,mul_assoc,mul_assoc]
  exact FrozenLog.component
    (FrozenLog.moving χ (U := fun _ => U z.1) hc ht lt h
      (FrozenLog.static (0:E) _ ht.le h) u.motion) z.2

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.frozenRate
#print axioms XuGap.ColumnWeights.frozen_nonnegative
#print axioms XuGap.ColumnWeights.frozen_price
