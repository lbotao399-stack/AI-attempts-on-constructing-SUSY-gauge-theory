import ColumnWeights.Constants

/-! The positive link supplies the column position. The selected row positions are the channel sites used by the original Gram construction, including the opposite root of a reversed bond. -/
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

def project (z : Coordinate (l*m)) : Site m := cell l m (center l) z.1.1

theorem metric (u z : Coordinate (l*m)) :
    distance l m (center l) u z = SourceWeights.dist (project u) (project z) := by
  simp only [distance,PhysicalWindows.cell,SourceWeights.dist,project,AxialCopies.cell_at]

def Located (a : Geometry H l m S T J K I) :=
  ∀ i p, (a.squareBase i p).1 = SourceWeights.face a i p

variable (atBase : Located a)

omit [Fintype H] [Fintype S] [Fintype T] in
include atBase in
theorem fine_position (i : H) (p : Plaquette (l*m)) (j : Fin 2) (c : Fin 3) :
    project (a.atRow (i,Sum.inl (p,j,c))) = faceSite a i p := by
  simp only [AxialCopies.Geometry.atRow,project,faceSite,atBase i p]

omit [Fintype H] [Fintype S] [Fintype T] in
include odd in
theorem noise_position (a : Geometry H l m S T J K I) (i : H) (e : Link m) (c : Fin 3) :
    project (a.atRow (i,Sum.inr (e,c))) = bondSite a i e := by
  simp only [AxialCopies.Geometry.atRow,project,bondSite,AxialCopies.root_cell odd]

def envelope (l m : ℕ) [NeZero l] [NeZero m] (a : Geometry H l m S T J K I)
    (live : Finset (Link (l*m))) (ρ A : ℝ)
    (r : parents live (potential a.read)) (z : Coordinate (l*m)) :=
  A * Real.exp (-ρ*distance l m (center l) (a.atRow r.val) z)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.project
#print axioms XuGap.ColumnWeights.metric
#print axioms XuGap.ColumnWeights.Located
#print axioms XuGap.ColumnWeights.fine_position
#print axioms XuGap.ColumnWeights.noise_position
#print axioms XuGap.ColumnWeights.envelope
