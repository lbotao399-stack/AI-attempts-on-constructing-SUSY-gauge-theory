import TreeSlice.Split

/-! The physical partition uses each positive plaquette and noise label once. All channels share these same two choices and the same predictor outcome. -/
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

def sector (D W t : ℝ) (A : Config (l*m)) (V Q : Config m)
    (fine : Finset (Plaquette (l*m))) (block : Finset (Link m)) :=
  weight χ (D*t) (curvature A) fine * weight χ (W*t) (noise V Q) block

theorem sector_nn (D W t : ℝ) (A : Config (l*m)) (V Q : Config m)
    (fine : Finset (Plaquette (l*m))) (block : Finset (Link m)) :
    0 ≤ sector χ D W t A V Q fine block :=
  mul_nonneg (nonnegative _ _ _ _) (nonnegative _ _ _ _)

theorem unity (D W t : ℝ) (A : Config (l*m)) (V Q : Config m) :
    ∑ fine ∈ Finset.univ.powerset, ∑ block ∈ Finset.univ.powerset,
      sector χ D W t A V Q fine block = 1 := by
  simp only [sector,← Finset.mul_sum,partition,mul_one]

structure Supported (D W t : ℝ) (A : Config (l*m)) (V Q : Config m)
    (fine : Finset (Plaquette (l*m))) (block : Finset (Link m)) : Prop where
  upper : ∀ p ∉ fine, curvature A p ≤ 2*(D*t)
  lower : ∀ p ∈ fine, D*t ≤ curvature A p
  quiet : ∀ b ∉ block, noise V Q b ≤ 2*(W*t)
  loud : ∀ b ∈ block, W*t ≤ noise V Q b

theorem supported (hd : 0 < D) (hw : 0 < W) (ht : 0 < t)
    (h : sector χ D W t A V Q fine block ≠ 0) :
    Supported D W t A V Q fine block := by
  have f := left_ne_zero_of_mul h
  have b := right_ne_zero_of_mul h
  exact ⟨fun _ i => (outside χ (mul_pos hd ht) (nonzero χ f i)).le,
    fun p i => (inside χ (r := curvature A p) (mul_pos hd ht) (Real.sqrt_nonneg _) (large χ f i)).le,
    fun _ i => (outside χ (mul_pos hw ht) (nonzero χ b i)).le,
    fun z i => (inside χ (r := noise V Q z) (mul_pos hw ht) (Real.sqrt_nonneg _) (large χ b i)).le⟩

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.sector
#print axioms XuGap.TreeSlice.sector_nn
#print axioms XuGap.TreeSlice.unity
#print axioms XuGap.TreeSlice.Supported
#print axioms XuGap.TreeSlice.supported
