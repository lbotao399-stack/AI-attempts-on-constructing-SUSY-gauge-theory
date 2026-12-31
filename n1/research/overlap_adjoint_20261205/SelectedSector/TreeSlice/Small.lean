import TreeSlice.Clear

/-! Recover the fine threshold and the original noise threshold on every required numerical comparison, also when the sector has only closed support. -/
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

variable (live : e ∈ liveLinks l m (center l) seeds tree r)
    (sub : locations l V δ fine block ⊆ seeds)
    (margin : (↑(M+B):ℝ) ≤ 10*r)
    (read : nativeSupDist (anchor (cell l m (center l) e.1))
      (anchor (cell l m (center l) f.1)) ≤ M)

variable (sec : Supported D W t A V Q fine block)
    (ht : 0 ≤ t) (hw : 0 ≤ W) (hD : 2*D ≤ 1)

include live sub margin read sec ht hD in
theorem regular (odd : l = 2*(l/2)+1) (size : l/2 + 9*R ≤ B*l) :
    bounded A (source l m f.1) R t := by
  refine from_faces ht fun p hp => ?_
  refine (sec.upper p (clear_fine live sub margin read odd size hp)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left ht hD

include live sub margin read sec ht hw in
theorem quiet : noiseAt V Q f ≤ 2*W*t := by
  rw [noiseAt,mul_assoc]
  split
  · exact sec.quiet _ (clear_noise live sub margin read)
  positivity

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.regular
#print axioms XuGap.TreeSlice.quiet
