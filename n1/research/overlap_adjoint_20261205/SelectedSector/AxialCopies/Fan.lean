import AxialCopies.Return
import PatchGap.Quantitative
import PatchGap.Covariance

/-! Normalization produces at least one path label. The complete pair roster, including zero-weight paths, lies at most two path lengths from the frame root. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]

open ActualNativeAxialWitnessGenerator851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_le distance_self distance_symm distance_add distance_reverse)
variable {B R : ℕ} {b x y : Site n}
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
open ActualNativeGroupedPathPrice851 (actualRouteReads stepStoredLink)
variable {e : Link n} {p q : List Step}

open ActualNativeGeneratedFlatGap851
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {F C D : ℕ}

omit [Fintype S] in
theorem fan_radius (f : PatchGap.Fan n S J)
    (h : ∀ x y j, (f.route x y j).length ≤ F) (r i : S) :
    nativeSupDist (anchor (f.site r)) (anchor (f.site i)) ≤ F := by
  have t : Finset.univ.Nonempty (α := J) := by
    by_contra u
    have v := f.total
    rw [Finset.not_nonempty_iff_eq_empty.mp u,Finset.sum_empty] at v
    exact zero_ne_one v
  obtain ⟨j,_⟩ := t
  have a := SignedRows.route_radius (f.site r) (f.route r i j)
  rw [f.ends] at a
  exact a.trans (h _ _ _)

theorem pair_radius (f : PatchGap.Fan n S J)
    (h : ∀ x y j, (f.route x y j).length ≤ F) (r : S)
    (he : e ∈ allPairReads f.site f.route) :
    nativeSupDist (anchor (f.site r)) (anchor e.1) ≤ 2*F := by
  classical
  simp only [allPairReads,Finset.mem_biUnion,Finset.mem_univ,true_and,List.mem_toFinset] at he
  obtain ⟨i,j,k,hk⟩ := he
  rw [two_mul]
  exact (distance_add _ _ _).trans
    (Nat.add_le_add (fan_radius f h r i) ((read_radius hk).trans (h i j k)))

variable {a : PatchGap.Predictor n S T J K I}

omit [Fintype S] [Fintype T] in
theorem connector_radius (h : a.Length F C)
    (he : e ∈ Finset.univ.biUnion fun i =>
      (pathReads (a.l.site (a.b.left i)) (a.conn i)).toFinset) :
    nativeSupDist (anchor a.start) (anchor e.1) ≤ F + C := by
  obtain ⟨i,_,k⟩ := Finset.mem_biUnion.mp he
  exact (distance_add _ _ _).trans (Nat.add_le_add (fan_radius a.l h.left a.b.r (a.b.left i))
    ((read_radius (List.mem_toFinset.mp k)).trans (h.conn i)))

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.fan_radius
#print axioms XuGap.AxialCopies.pair_radius
#print axioms XuGap.AxialCopies.connector_radius
