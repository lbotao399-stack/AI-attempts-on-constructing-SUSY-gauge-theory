import TreeSlice.Boundary

/-! A nonzero mixed derivative of the actual finite sector retains every inequality, including the endpoints of both profiles. No differentiation of a hard decision enters. -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → Config (l*m)} {Y Z : E → Config m}

theorem differentiated (hd : 0 < D) (hw : 0 < W) (ht : 0 < t)
    (f : ∀ p, Continuous (fun x => B x p)) (g : ∀ b, Continuous (fun x => Y x b))
    (k : ∀ b, Continuous (fun x => Z x b)) {x : E} {j : ℕ}
    (h : iteratedFDeriv ℝ j (fun x => sector χ D W t (B x) (Y x) (Z x) fine block) x ≠ 0) :
    Supported D W t (B x) (Y x) (Z x) fine block := by
  refine support χ hd hw ht (fun p => ?_) (fun b => ?_)
    (support_iteratedFDeriv_subset j (𝕜 := ℝ) h)
  · unfold curvature AxialCopies.face
    exact FrozenLog.chord_cont.comp (((f _).mul (f _)).mul ((f _).mul (f _)).inv)
  exact FrozenLog.chord_cont.comp ((g b).mul (k b).inv)

theorem fixed (hd : 0 < D) (hw : 0 < W) (ht : 0 < t)
    (g : ∀ b, Continuous (fun x => Y x b)) {x : E} {j : ℕ}
    (h : iteratedFDeriv ℝ j (fun x => sector χ D W t A (Y x) Q fine block) x ≠ 0) :
    Supported D W t A (Y x) Q fine block :=
  differentiated χ (B := fun _ => A) (Z := fun _ => Q) hd hw ht
    (fun _ => continuous_const) g (fun _ => continuous_const) h

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.differentiated
#print axioms XuGap.TreeSlice.fixed
