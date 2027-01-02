import TreeSlice.Crossing

/-! The containing box is indexed by positive plaquettes. Zero and reversed axes in the axial slide require no additional terms in the physical sum. -/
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

open AxialCopies (weak_chord conversion conversion_nn)
variable {t : ℝ}

open PatchGap (Plaquette)

def curvature (U : Config n) (p : Plaquette n) := chord (face U p.1 p.2.1.1 p.2.1.2)

def box (x : Site n) (R : ℕ) :=
  (Finset.univ : Finset (Plaquette n)).filter
    fun p => nativeSupDist (anchor x) (anchor p.1) ≤ 9*R

def total (U : Config n) (x : Site n) (R : ℕ) := ∑ p ∈ box x R, curvature U p

theorem total_nn (U : Config n) (x : Site n) (R : ℕ) : 0 ≤ total U x R :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem from_faces (ht : 0 ≤ t) (h : ∀ p ∈ box x R, curvature U p ≤ t) :
    bounded U x R t := by
  intro y hy i j
  have b (i j : Fin 4) (k : i < j) : chord (face U y i j) ≤ t :=
    h (y,⟨(i,j),k⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  rcases lt_trichotomy i j with r|rfl|r
  · exact b i j r
  · rwa [AxialCopies.same_axis]
  rw [AxialCopies.swap_axis]
  exact b j i r

theorem box_bound (U : Config n) (x : Site n) (R : ℕ) :
    bounded U x R (total U x R) :=
  from_faces (total_nn _ _ _) fun _ hp =>
    Finset.single_le_sum (f := curvature U) (fun _ _ => Real.sqrt_nonneg _) hp

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.curvature
#print axioms XuGap.TreeSlice.box
#print axioms XuGap.TreeSlice.total
#print axioms XuGap.TreeSlice.total_nn
#print axioms XuGap.TreeSlice.from_faces
#print axioms XuGap.TreeSlice.box_bound
