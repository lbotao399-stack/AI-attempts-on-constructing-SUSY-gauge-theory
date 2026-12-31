import TreeSlice.Sectors

/-! The same non-strict inequalities hold on the closure of the sector. This also covers every nonzero derivative along any continuous motion of the physical inputs. -/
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

variable {E : Type} [TopologicalSpace E] {B : E → Config (l*m)} {Y Z : E → Config m}

theorem support (hd : 0 < D) (hw : 0 < W) (ht : 0 < t)
    (f : ∀ p, Continuous (fun x => curvature (B x) p))
    (g : ∀ b, Continuous (fun x => noise (Y x) (Z x) b))
    {x : E} (h : x ∈ tsupport (fun x => sector χ D W t (B x) (Y x) (Z x) fine block)) :
    Supported D W t (B x) (Y x) (Z x) fine block := by
  have k : ∀ y ∈ Function.support (fun x => sector χ D W t (B x) (Y x) (Z x) fine block),
      Supported D W t (B y) (Y y) (Z y) fine block :=
    fun _ q => supported χ hd hw ht q
  exact ⟨fun p a => closure_minimal (fun y hy => (k y hy).upper p a)
      (isClosed_le (f p) continuous_const) h,
    fun p a => closure_minimal (fun y hy => (k y hy).lower p a)
      (isClosed_le continuous_const (f p)) h,
    fun b a => closure_minimal (fun y hy => (k y hy).quiet b a)
      (isClosed_le (g b) continuous_const) h,
    fun b a => closure_minimal (fun y hy => (k y hy).loud b a)
      (isClosed_le continuous_const (g b)) h⟩

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.support
