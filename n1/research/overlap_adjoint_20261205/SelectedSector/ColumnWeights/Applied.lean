import ColumnWeights.Clipped

/-! Apply the held estimates on an arbitrary frozen set with the original selected parents. The amplified constants are independent of the period and of the unobserved group inputs. -/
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

variable {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {live fixed : Finset (Link (l*m))}
    {o : ActualNativeFaceSelectorBall851.Site m} {X : E → Data H (l*m) m}
    {i : H} {p : Plaquette (l*m)} {e : Link m} {c : Fin 3} {j : Fin 2}
    (b : Estimates N a live X P B₀ o t W D A B ρ Z k)

open ActualStoredFaceSelectorPrice851 (anchor)
open PhysicalWindows (distance)
variable (odd : l = 2*(l/2)+1)

variable (atBase : Located a) (sq : Squares a M)

open PhysicalWindows (total)
open FrozenLog (Profile offset)
variable (χ : Profile) (U : Config (l*m)) (Y : Config m)
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {c₀ : ℝ}
    (hc : 0 < c₀) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

def rowCost (N P l B₀ : ℕ) (A ρ Z : ℝ) :=
  response N P B₀ A ρ Z * total l (ρ/2)

def colCost (H : Type) [Fintype H] (N P l B₀ : ℕ) (A ρ Z : ℝ) :=
  response N P B₀ A ρ Z * columnTotal H l (ρ/2)

def forceCost (χ : Profile) {c₀ : ℝ} (hc : 0 < c₀)
    (N P l B₀ : ℕ) (A B ρ Z k : ℝ) :=
  affine N P B ρ Z k + rowCost N P l B₀ A ρ Z *
    (SourceWeights.moment (ρ/2) (P*N) * FrozenLog.cost χ N hc)

include b odd atBase sq in
theorem summed :
    Prices (distance l m (center l)) (ρ/2) (a.atRow ∘ Subtype.val)
      (envelope l m a live ρ (response N P B₀ A ρ Z))
      (rowCost N P l B₀ A ρ Z) (colCost H N P l B₀ A ρ Z) :=
  prices odd atBase sq b.decay (response_nn b) _

include b odd atBase sq hc le in
theorem held_rows (fixed : Finset (Link (l*m))) :
    Weighted N P o (0:E) t (rate N P W D + frozenRate N W)
      (fun w => keep live (potential a.read) (held fixed (offset χ U Y L c₀ t w) (rows (X w))))
      (a.atRow ∘ Subtype.val) (envelope l m a live ρ (response N P B₀ A ρ Z))
      (forceCost χ hc N P l B₀ A B ρ Z k) :=
  Weighted.hold (raw b odd atBase sq) (summed b odd atBase sq) (half_pos b.decay)
    (fixed := fixed) (offset := offset χ U Y L c₀ t) (frozen_nonnegative b.velocity _)
    (FrozenLog.cost_nn χ _ hc) (fun z _ => frozen_price χ U Y hc b.pos b.small b.velocity le N z)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.rowCost
#print axioms XuGap.ColumnWeights.colCost
#print axioms XuGap.ColumnWeights.forceCost
#print axioms XuGap.ColumnWeights.summed
#print axioms XuGap.ColumnWeights.held_rows
