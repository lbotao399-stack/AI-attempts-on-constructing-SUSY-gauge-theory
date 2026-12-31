import AxialCopies.Copy
import PhysicalWindows.Clear

/-! Flag all four incident sites of each unoriented output square with strictly excessive chord. Equality remains on the good branch. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

variable {V : Config m} {δ : ℝ} {z w : Site m}

def incident (z : Site m) (i j : Fin 4) : Finset (Site m) :=
  {z, advance z i, advance z j, advance (advance z i) j}

def bad (V : Config m) (δ : ℝ) : Finset (ActualNativeFaceSelectorBall851.Site m) := by
  classical
  exact Finset.univ.filter fun a => ∃ y i j, i < j ∧ δ < chord (face V y i j) ∧
    a ∈ (incident y i j).image anchor

theorem excess (h : i < j) (q : δ < chord (face V z i j)) (a : w ∈ incident z i j) :
    anchor w ∈ bad V δ := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,i,j,h,q,Finset.mem_image_of_mem _ a⟩

open scoped Matrix.Norms.L2Operator in
theorem same_axis (z : Site m) (i : Fin 4) (V : Config m) : chord (face V z i i) = 0 := by
  rw [← interchange,distance,sub_self,norm_zero]

theorem swap_axis (z : Site m) (i j : Fin 4) (V : Config m) :
    chord (face V z i j) = chord (face V z j i) := by
  rw [← interchange,← interchange,reverse]

theorem good (hd : 0 ≤ δ) (h : anchor z ∉ bad V δ) (i j : Fin 4) :
    chord (face V z i j) ≤ δ := by
  have aux (k s : Fin 4) (a : k < s) : chord (face V z k s) ≤ δ :=
    le_of_not_gt fun q => h (excess a q (by simp [incident]))
  rcases lt_trichotomy i j with e|rfl|e
  · exact aux _ _ e
  · rw [same_axis]; exact hd
  rw [swap_axis]
  exact aux _ _ e

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.incident
#print axioms XuGap.AxialCopies.bad
#print axioms XuGap.AxialCopies.excess
#print axioms XuGap.AxialCopies.same_axis
#print axioms XuGap.AxialCopies.swap_axis
#print axioms XuGap.AxialCopies.good
