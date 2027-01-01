import ColumnWeights.Neighborhood

/-! The physical entries and the parent test are independent of the auxiliary squareBase field. Use the initial vertex of the actual signed traversal for all face channels. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt)
open LocalRows (tau tau_nn)
open SourceWeights (Estimates moment)
open AxialCopies (Geometry Squares cell center root)
open PatchGap (Label Plaquette potential Data rows)
open PhysicalWindows (Coordinate parents keep held distance)
open ActualSelectedGramWindowBinding851 (fullSelectedGram fullSelectedSource)
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P B₀ M l m : ℕ} [NeZero l] [NeZero m]
    {t D A B W ρ Z k : ℝ}
    {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {live fixed : Finset (Link (l*m))}
    {o : ActualNativeFaceSelectorBall851.Site m} {X : E → Data H (l*m) m}
    (b : Estimates N a live X P B₀ o t W D A B ρ Z k)
    (sq : Squares a M)

def anchored (a : Geometry H l m S T J K I) : Geometry H l m S T J K I :=
  { a with squareBase := fun i p => (SourceWeights.face a i p, (a.squareBase i p).2) }

omit [Fintype H] [Fintype S] [Fintype T] in
theorem initial (a : Geometry H l m S T J K I) : Located (anchored a) :=
  fun _ _ => rfl

omit [Fintype H] [Fintype S] [Fintype T] in
include sq in
theorem anchored_squares : Squares (anchored a) M := ⟨sq.loops,sq.reach⟩

include b in
theorem anchored_rows : Estimates N (anchored a) live X P B₀ o t W D A B ρ Z k :=
  ⟨⟨b.pos,b.small,b.rate,b.linear,b.affine,b.support,b.square,b.bond⟩,
    b.decay,b.velocity,b.constant,b.weights,b.face_rows,b.noise_rows⟩

omit [Fintype H] in
theorem same_read (a : Geometry H l m S T J K I) :
    (anchored a).read = a.read := rfl

omit [Fintype H] in
theorem same_entries (a : Geometry H l m S T J K I)
    (d : AxialCopies.Terms H l m) (V : Config m) :
    AxialCopies.entries (anchored a) d V = AxialCopies.entries a d V := rfl

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.anchored
#print axioms XuGap.ColumnWeights.initial
#print axioms XuGap.ColumnWeights.anchored_squares
#print axioms XuGap.ColumnWeights.anchored_rows
#print axioms XuGap.ColumnWeights.same_read
#print axioms XuGap.ColumnWeights.same_entries
