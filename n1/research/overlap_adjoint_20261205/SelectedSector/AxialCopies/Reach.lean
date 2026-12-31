import AxialCopies.Lift

/-! Connect the two frame roots through any actual connector. Normalization ensures there is one. This bounds the entire bond roster even for a selected bond away from the crossing used in reconstruction. -/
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

variable {a : PatchGap.Predictor n S T J K I}

omit [Fintype S] [Fintype T] in
theorem roots (d : a.Length F C) :
    nativeSupDist (anchor a.start) (anchor a.finish) ≤ 2*F+C := by
  have t : Finset.univ.Nonempty (α := I) := by
    by_contra u
    have v := a.b.total
    rw [Finset.not_nonempty_iff_eq_empty.mp u,Finset.sum_empty] at v
    exact zero_ne_one v
  obtain ⟨i,_⟩ := t
  have c := SignedRows.route_radius (a.l.site (a.b.left i)) (a.conn i)
  rw [a.ends] at c
  have h := (distance_add _ _ _).trans (Nat.add_le_add
    (fan_radius a.l d.left a.b.r (a.b.left i)) (c.trans (d.conn i)))
  exact ((distance_add _ _ _).trans (Nat.add_le_add h
    (fan_radius a.r d.right (a.b.right i) a.b.s))).trans (by omega)

theorem all_reads (d : a.Length F C) (he : e ∈ a.links) :
    nativeSupDist (anchor a.start) (anchor e.1) ≤ 4*F+C := by
  simp only [PatchGap.Predictor.links,Finset.mem_union] at he
  rcases he with (h|h)|h
  · exact (pair_radius a.l d.left a.b.r h).trans (by omega)
  · exact ((distance_add _ _ _).trans (Nat.add_le_add (roots d)
      (pair_radius a.r d.right a.b.s h))).trans (by omega)
  exact (connector_radius d h).trans (by omega)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.roots
#print axioms XuGap.AxialCopies.all_reads
