import AxialCopies.Terms

/-! Generate all three support statements for the actual row selector. No central support condition is imposed on a field-dependent matrix. -/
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

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (Coordinate)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

variable (a : Geometry H l m S T J K I)

open scoped Matrix.Norms.Operator

theorem fixed_oriented {h : H} {b : Link m} {U : Config (l*m)} {z : Coordinate (l*m)}
    (hz : z.1 ∉ (a.bond h b).links) (s : ℝ) :
    a.Q h b (PatchGap.vary U z s) = a.Q h b U := by
  rw [Geometry.Q,Geometry.Q,fixed_prediction _ hz]

theorem zero_oriented {h : H} {b : Link m} {U : Config (l*m)} {z : Coordinate (l*m)}
    (hz : z.1 ∉ (a.bond h b).links) (i : Fin 3) :
    PatchGap.rightRead (a.Q h b) U i z = 0 := by
  have t : PatchGap.slope (a.Q h b) U z = 0 := by
    unfold PatchGap.slope
    simp only [fixed_oriented a hz]
    exact (hasDerivAt_const (0:ℝ) (fundamental (a.Q h b U))).deriv
  rw [PatchGap.rightRead,t,zero_mul,map_zero]

theorem supported (d : Terms H l m) (V : Config m) :
    PatchGap.Supported a.read (entries a d V) := by
  constructor
  · intro h p i z hz
    change z.1 ∉ PatchGap.possible (a.traversal h p) at hz
    simp only [entries,PatchGap.word_zero _ _ _ hz,map_zero]
  · intro h p i q j hq
    exact if_neg hq
  · intro h b i z hz
    exact zero_oriented a (h := h) (b := b) (z := z)
      (fun k => hz (Finset.mem_union_left _ k)) i

theorem possible (d : Terms H l m) (V : Config m) :
    PhysicalWindows.possible (PatchGap.rows (entries a d V)) (PatchGap.potential a.read) :=
  PatchGap.support _ (supported a d V)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.fixed_oriented
#print axioms XuGap.AxialCopies.zero_oriented
#print axioms XuGap.AxialCopies.supported
#print axioms XuGap.AxialCopies.possible
