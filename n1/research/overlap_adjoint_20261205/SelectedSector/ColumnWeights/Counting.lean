import ColumnWeights.Displacement

/-! Uniform sums over all positive columns and retained scalar rows. The column estimate pays for the channel displacement and counts every color and component. -/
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

open PhysicalWindows (total total_nn volume)
open WindowJets (rowWeight)
variable (hρ : 0 < ρ) (ha : 0 ≤ A)

def columnTotal (H : Type) [Fintype H] (l : ℕ) (α : ℝ) :=
  Real.exp α * ((Fintype.card (Tags H):ℝ)*total l α)

theorem column_nn (H : Type) [Fintype H] (l : ℕ) (α : ℝ) : 0 ≤ columnTotal H l α :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (total_nn _ _))

omit [Fintype S] [Fintype T] in
include odd atBase sq in
theorem column_volume (h : 0 < α) (s : Finset (Label H (l*m) m)) (z : Coordinate (l*m)) :
    ∑ r : s, Real.exp (-α*distance l m (center l) (a.atRow r.val) z) ≤ columnTotal H l α := by
  refine (Finset.sum_le_sum fun r _ => pay_shift odd atBase sq h.le r.val z).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (count odd s (fun u => Real.exp (-α*distance l m (center l) z u))
    (fun u => (Real.exp_pos _).le)).trans ?_
  exact mul_le_mul_of_nonneg_left (volume _ h z) (Nat.cast_nonneg _)

theorem split_exp (ρ d : ℝ) :
    Real.exp (-ρ*d) * Real.exp (ρ/2*d) = Real.exp (-(ρ/2)*d) := by
  rw [← Real.exp_add]
  congr 1
  ring

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.columnTotal
#print axioms XuGap.ColumnWeights.column_nn
#print axioms XuGap.ColumnWeights.column_volume
#print axioms XuGap.ColumnWeights.split_exp
