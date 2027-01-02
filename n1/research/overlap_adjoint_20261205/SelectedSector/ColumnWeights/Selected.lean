import ColumnWeights.Positions

/-! Before inserting the frozen offsets, all selected coefficients are bounded by a single matrix with exponential decay. The derivative rate uses the local weight at the row. -/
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

include b odd atBase sq in
theorem selected_response (r : parents live (potential a.read)) (z : Coordinate (l*m)) :
    marked N (0:E) t (rate N P W D*tau P o (project (a.atRow r.val)))
      (envelope l m a live ρ (response N P B₀ A ρ Z) r z)
      (fun v => (keep live (potential a.read) (rows (X v))).L r z) := by
  rw [envelope,metric]
  rcases r with ⟨⟨i,⟨p,j,c⟩|⟨e,c⟩⟩,h⟩
  · simp only [fine_position atBase]
    exact face_linear b sq h z
  simp only [noise_position odd]
  exact noise_linear b h z

include b odd atBase sq in
theorem selected_offset (r : parents live (potential a.read)) :
    priced N (0:E) (rate N P W D*tau P o (project (a.atRow r.val))) (t*affine N P B ρ Z k)
      (fun v => (keep live (potential a.read) (rows (X v))).f r) := by
  rcases r with ⟨⟨i,⟨p,j,c⟩|⟨e,c⟩⟩,h⟩
  · simp only [fine_position atBase]
    exact face_source b sq h
  simp only [noise_position odd]
  exact noise_source b h

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.selected_response
#print axioms XuGap.ColumnWeights.selected_offset
