import TreeSlice.Rows

/-! Pass to all scalar components and all selected parents on one open neighborhood. The offset is arbitrary, including for a formal selection. -/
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

open PhysicalWindows (keep held activeSet Coordinate frozen)
open FrozenLog (offset trueLog)
open HeldChart (left)

include q ws small sample in
theorem roster :
    ∀ᶠ Y in 𝓝 V, ∀ (D : Terms H l m) (fixed : Finset (Link (l*m))) (off : Coordinate (l*m) → ℝ),
    keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held fixed off (rows (tagged j P D Y))) =
    keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held fixed off (rows (entries j D Y))) := by
  classical
  let A := parents (liveLinks l m (center l) seeds tree r) (potential j.read)
  have r0 := eventually_all.mpr (fun y : A => row q ws small P sample y.property)
  filter_upwards [r0] with Y hY
  intro D fixed off
  rw [keep,keep,Sprint19.Rows.mk.injEq]
  constructor
  · exact funext fun y => funext (hY y D).1
  funext y
  simp only [held,rows,(hY y D).2,(hY y D).1]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Link m → E →L[ℝ] (Fin 3 → ℝ))

include q ws small sample in
theorem along :
    ∀ᶠ x in 𝓝 (0:E), ∀ (D : Terms H l m) (fixed : Finset (Link (l*m))) (off : Coordinate (l*m) → ℝ),
    keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held fixed off (rows (tagged j P D (left L V t x)))) =
    keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held fixed off (rows (entries j D (left L V t x)))) := by
  have c : Continuous (left L V t) := continuous_pi (HeldChart.left_cont L V)
  have m := c.tendsto 0
  rw [HeldChart.left_center] at m
  exact m.eventually (roster q ws small P sample)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.roster
#print axioms XuGap.TreeSlice.along
