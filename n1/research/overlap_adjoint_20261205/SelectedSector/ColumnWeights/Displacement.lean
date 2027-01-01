import ColumnWeights.Labels

/-! Comparing the channel anchor with the positive coordinate costs at most one step. This estimate only enters after selection. -/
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

omit [Fintype H] [Fintype S] [Fintype T] in
include odd atBase sq in
theorem shift (r : Label H (l*m) m) :
    distance l m (center l) (a.atRow r) (encode (l := l) r).1 ≤ 1 := by
  rw [metric]
  rcases r with ⟨i,⟨p,j,c⟩|⟨e,c⟩⟩
  · rw [fine_position atBase]
    simp only [SourceWeights.dist,encode,project]
    exact_mod_cast SourceWeights.face_shift sq i p
  rw [noise_position odd]
  simp only [SourceWeights.dist,encode,project,AxialCopies.root_cell odd]
  exact_mod_cast SourceWeights.bond_shift a i e

omit [Fintype H] [Fintype S] [Fintype T] in
include odd atBase sq in
theorem pay_shift (ha : 0 ≤ α) (r : Label H (l*m) m) (z : Coordinate (l*m)) :
    Real.exp (-α*distance l m (center l) (a.atRow r) z) ≤
      Real.exp α * Real.exp (-α*distance l m (center l) z (encode (l := l) r).1) := by
  have g := PhysicalWindows.geometry l m (center l)
  have h := g.tri z (encode (l := l) r).1 (a.atRow r)
  rw [g.symm z (a.atRow r)] at h
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left (shift odd atBase sq r) ha]

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.shift
#print axioms XuGap.ColumnWeights.pay_shift
