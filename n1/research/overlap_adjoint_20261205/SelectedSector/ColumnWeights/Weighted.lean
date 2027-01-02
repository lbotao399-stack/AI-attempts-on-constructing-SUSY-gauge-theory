import ColumnWeights.Prices

/-! Represent the row-dependent direction rate separately from the coefficient prices. At zero weight exponent this is the constant-rate hypothesis of the moving window. -/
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

structure Weighted (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (x : E) (t D : ℝ) (V : E → Rows (Coordinate (l*m)) F)
    (a : F → Coordinate (l*m)) (J : F → Coordinate (l*m) → ℝ) (T : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1
  rate : 0 ≤ D
  cost : 0 ≤ T
  linear : ∀ r z, marked N x t (D*tau P o (project (a r))) (J r z) (fun w => (V w).L r z)
  source : ∀ r, priced N x (D*tau P o (project (a r))) (t*T) (fun w => (V w).f r)

omit [Fintype F] in
theorem Weighted.uniform (p : Weighted N 0 o x t D V a J T) :
    RowsAt N x t D V J T := by
  refine ⟨p.pos.le,p.small,p.rate,p.cost,?_,?_⟩
  · simpa only [tau,pow_zero,mul_one] using p.linear
  simpa only [tau,pow_zero,mul_one] using p.source

variable {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {live fixed : Finset (Link (l*m))}
    {X : E → Data H (l*m) m}
    {i : H} {p : Plaquette (l*m)} {e : Link m} {c : Fin 3} {j : Fin 2}
    (b : Estimates N a live X P B₀ o t W D A B ρ Z k)

open ActualStoredFaceSelectorPrice851 (anchor)
open PhysicalWindows (distance)
variable (odd : l = 2*(l/2)+1)

variable (atBase : Located a) (sq : Squares a M)

include b odd atBase sq in
theorem raw :
    Weighted N P o (0:E) t (rate N P W D)
      (fun w => keep live (potential a.read) (rows (X w))) (a.atRow ∘ Subtype.val)
      (envelope l m a live ρ (response N P B₀ A ρ Z)) (affine N P B ρ Z k) :=
  ⟨b.pos,b.small,rate_nn b,affine_nn b,selected_response b odd atBase sq,selected_offset b odd atBase sq⟩

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Weighted
#print axioms XuGap.ColumnWeights.Weighted.uniform
#print axioms XuGap.ColumnWeights.raw
