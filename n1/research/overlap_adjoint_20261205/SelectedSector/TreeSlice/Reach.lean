import TreeSlice.Small

/-! Each selected potential has one live witness. Bound the distance to every other potential input by visiting the same physical parent, irrespective of coefficient values. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (Paths source center cell cell_advance crosses bond copied axial lowerCorner face)
variable {l m : ℕ} [NeZero l] [NeZero m] {R : ℕ}
    {tree : Finset (Link (l*m))} {e : Link (l*m)} (a : Paths l m tree)
    {A : Config (l*m)} {V : Config m}

open FrozenLog (Profile)
open PatchGap (Plaquette)
open AxialCopies (incident bad)
variable (χ : Profile) {Q : Config m} {t D W r : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}

open OccupiedCover (distance_add distance_reverse distance_self)
open PhysicalWindows (liveLinks parents)
variable {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {B M : ℕ} {f : Link (l*m)}

open AxialCopies (Bonds Geometry Squares)
open PatchGap (Bond Label potential)
variable {S T J K I H : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {F C : ℕ} {s : Finset (Bond S T I)} {h : H} {j : Geometry H l m S T J K I}
    (w : Bonds j F C R s) (u : Squares j M) (size : 8*l+1 + 2*F + C ≤ R)
    (scale : 8*R ≤ B*l)

def span (B M : ℕ) := max (2*(M+1)) B

include w size in
theorem bond_range {b : Link m} (he : e ∈ j.read.bond h b) :
    nativeSupDist (anchor (j.bond h b).start) (anchor e.1) ≤ 4*R := by
  rcases Finset.mem_union.mp he with t|t
  · exact (AxialCopies.all_reads (w.lengths _ _) t).trans (by omega)
  exact w.extra _ _ _ t

include w size u scale in
theorem reach {i : Label H (l*m) m}
    (he : e ∈ potential j.read i) (hf : f ∈ potential j.read i) :
    nativeSupDist (anchor (cell l m (center l) e.1))
      (anchor (cell l m (center l) f.1)) ≤ span B M := by
  rcases i with ⟨k,⟨p,y,c⟩|⟨b,c⟩⟩
  · change e ∈ PatchGap.fineReads j.read k p at he
    change f ∈ PatchGap.fineReads j.read k p at hf
    exact ((distance_add _ _ _).trans (Nat.add_le_add
      ((distance_reverse _ _).trans (AxialCopies.fine_range u he))
      (AxialCopies.fine_range u hf))).trans (by unfold span; omega)
  change e ∈ j.read.bond k b at he
  change f ∈ j.read.bond k b at hf
  rw [AxialCopies.cell_at,AxialCopies.cell_at]
  refine (OccupiedCover.parent_distance _ (b := B) ?_).trans (le_max_right _ _)
  exact ((distance_add _ _ _).trans (Nat.add_le_add
    ((distance_reverse _ _).trans (bond_range w size he))
    (bond_range w size hf))).trans (by omega)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.span
#print axioms XuGap.TreeSlice.bond_range
#print axioms XuGap.TreeSlice.reach
