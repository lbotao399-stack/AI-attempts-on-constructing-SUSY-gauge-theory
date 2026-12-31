import TreeSlice.Chart

/-! The physical offset and the true log give equal selected affine constants on a common neighborhood in the full direction space. The path weights and source factors may vary there. -/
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

open FrozenLog (square width width_nn ceiling delay)
open HeldChart (logarithm)
variable (cap : ceiling (coefficient l R F C s d v W) ≤ c) (late : t ≤ delay c)

open PhysicalWindows (keep held frozen)
open PatchGap (rows)
open AxialCopies (entries Terms)
open HeldChart (left)
open FrozenLog (trueLog offset)
variable [Fintype H] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Link m → E →L[ℝ] (Fin 3 → ℝ)) (Z : E → Terms H l m)

include a q cap late in
theorem constants :
    (fun x => (keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held (frozen l m (center l) seeds tree r) (offset χ A V L c t x)
        (rows (entries j (Z x) (left L V t x))))).f) =ᶠ[𝓝 0]
    (fun x => (keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held (frozen l m (center l) seeds tree r) (trueLog (t := t) A V L x)
        (rows (entries j (Z x) (left L V t x))))).f) := by
  have nn : 0 ≤ coefficient l R F C s d v W := coefficient_nn q.noise.le
  exact FrozenLog.agreement χ A V L (nn.trans_lt ((FrozenLog.larger nn).1.trans_le cap))
    q.pos late nn cap j Z (fun _ h _ k _ => parent a q h k)

include a q cap late in
theorem derivatives (i : ℕ) :
    iteratedFDeriv ℝ i (fun x => (keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held (frozen l m (center l) seeds tree r) (offset χ A V L c t x)
        (rows (entries j (Z x) (left L V t x))))).f) 0 =
    iteratedFDeriv ℝ i (fun x => (keep (liveLinks l m (center l) seeds tree r) (potential j.read)
      (held (frozen l m (center l) seeds tree r) (trueLog (t := t) A V L x)
        (rows (entries j (Z x) (left L V t x))))).f) 0 :=
  ((constants a χ q cap late L Z).iteratedFDeriv ℝ i).self_of_nhds

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.constants
#print axioms XuGap.TreeSlice.derivatives
