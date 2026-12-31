import TreeSlice.Sector

/-! The original fine-field chord follows simultaneously on every active link and every potential input of every selected parent. -/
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
variable {n : ℕ} [NeZero n] {x y : Site n} {p : List Step}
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

    {d v c : ℝ}

variable (q : Sector j h s A V Q tree seeds fine block F C R B M t δ D W d v r)

include a q in
theorem estimate (live : e ∈ liveLinks l m (center l) seeds tree r)
    (dist : nativeSupDist (anchor (cell l m (center l) e.1))
      (anchor (cell l m (center l) f.1)) ≤ span B M) :
    chord (A f * (copied l (center l) V f)⁻¹) ≤ coefficient l R F C s d v W*t := by
  have k := regular live q.sub q.margin dist q.support q.pos.le q.tight q.odd q.box
  rw [coefficient,add_mul]
  exact (comparison a q.bonds q.size q.period q.one q.pair q.connector q.choice V q.pos.le k).trans
    (add_le_add le_rfl (quiet live q.sub q.margin dist q.support q.pos.le q.noise.le))

include a q in
theorem active (live : e ∈ liveLinks l m (center l) seeds tree r) :
    chord (A e * (copied l (center l) V e)⁻¹) ≤ coefficient l R F C s d v W*t :=
  estimate a q live (by rw [distance_self]; exact Nat.zero_le _)

include a q in
theorem parent [Fintype H] {i : Label H (l*m) m}
    (retained : i ∈ parents (liveLinks l m (center l) seeds tree r) (potential j.read))
    (read : f ∈ potential j.read i) :
    chord (A f * (copied l (center l) V f)⁻¹) ≤ coefficient l R F C s d v W*t := by
  obtain ⟨e,he,live⟩ := PhysicalWindows.selected.mp retained
  have k := q.box
  exact estimate a q live (reach q.bonds q.squares q.size (by omega) he read)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.estimate
#print axioms XuGap.TreeSlice.active
#print axioms XuGap.TreeSlice.parent
