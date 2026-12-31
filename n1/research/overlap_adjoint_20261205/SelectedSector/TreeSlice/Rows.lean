import TreeSlice.Selected

/-! Evaluate a prescribed tagged policy on every positive predictor. Apply the inverse to its complete outcome for reversed rows. Both the nonlinear anchor and the exact right derivative use the same policy. -/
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

open PatchGap (Data coeff constant coord rows)
open AxialCopies (entries)
variable (P : H → Link m → Config (l*m) → SU2)
    (sample : ∀ i b U, obeys (j.bond i b) U d v (P i b U))

def tagged (j : Geometry H l m S T J K I) (P : H → Link m → Config (l*m) → SU2)
    (D : Terms H l m) (V : Config m) : Data H (l*m) m :=
  { entries j D V with
    bond i b c := coord c (fundamental
      (orient (j.forward i b) (V b) * (orient (j.forward i b)
        (P i b (copied l (center l) V)))⁻¹))
    Q i b := rightRead (fun U => orient (j.forward i b) (P i b U)) (copied l (center l) V) }

theorem copied_continuous (l m : ℕ) [NeZero l] [NeZero m] :
    Continuous (fun Y : Config m => copied l (center l) Y) := by
  refine continuous_pi fun e => ?_
  unfold copied
  split
  · exact continuous_apply _
  exact continuous_const

include q ws small sample in
theorem row {y : Label H (l*m) m}
    (r0 : y ∈ parents (liveLinks l m (center l) seeds tree r) (potential j.read)) :
    ∀ᶠ Y in 𝓝 V, ∀ D : Terms H l m,
      (∀ z, coeff (tagged j P D Y) y z = coeff (entries j D Y) y z) ∧
      constant (tagged j P D Y) y = constant (entries j D Y) y := by
  rcases y with ⟨i,⟨p,z,c⟩|⟨b,c⟩⟩
  · exact Eventually.of_forall fun _ _ => by simp only [PatchGap.coeff,constant,tagged,implies_true,and_self]
  have y := copied_tags (i := i) (b := b) (α := c) q ws small r0
  filter_upwards [((copied_continuous l m).tendsto V).eventually y] with Y hY
  obtain ⟨a,b'⟩ := hY (P i b) (sample i b)
  intro D
  simp only [PatchGap.coeff,constant,tagged,entries,AxialCopies.output,b',a,implies_true,and_self]

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.tagged
#print axioms XuGap.TreeSlice.copied_continuous
#print axioms XuGap.TreeSlice.row
