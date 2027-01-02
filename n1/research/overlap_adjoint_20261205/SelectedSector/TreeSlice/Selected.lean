import TreeSlice.Oriented

/-! For every retained positive or reversed noise row at the copied coarse field, the simultaneous tag conclusion now follows from the physical flag test and the numerical band. -/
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

open AxialCopies (Admitted Terms orient)
open PatchGap (rightRead)
variable [Fintype H] {k : ℝ} {Z : Terms H l m}
    (q : Admitted j Z V seeds h F C R B s t δ r k)
    (ws : Bonds j F C R s)
    (small : t ≤ band F C s (16*B*k) d v)
    {i : H} {b : Link m} {α : Fin 3}

include q ws small in
theorem copied_tags
    (retained : (i,Sum.inr (b,α)) ∈ parents (liveLinks l m (center l) seeds tree r)
      (potential j.read)) :
    ∀ᶠ A in 𝓝 (copied l (center l) V), ∀ (P : Config (l*m) → SU2),
      (∀ U, obeys (j.bond i b) U d v (P U)) →
      orient (j.forward i b) (P A) = j.Q i b A ∧
      rightRead (fun U => orient (j.forward i b) (P U)) A = rightRead (j.Q i b) A := by
  obtain ⟨e,he,live⟩ := PhysicalWindows.selected.mp retained
  change e ∈ j.read.bond i b at he
  have a := AxialCopies.bond_weak q ws he live
  have hk := nonneg_of_mul_nonneg_left (q.nn.trans q.bound) q.pos
  have g : 16*(B:ℝ)*δ ≤ 16*B*k*t := by
    rw [mul_assoc _ k t]
    exact mul_le_mul_of_nonneg_left q.bound (by positivity)
  have y := all_tags (by positivity) q.pos small (ws.templates i b) (ws.lengths i b)
    (g := AxialCopies.frame l (center l) V e.1 B)
    (U := copied l (center l) V) (fun f k => (a.test f k).trans g)
  filter_upwards [y] with A hA
  exact fun P rule => hA P rule (j.forward i b)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.copied_tags
