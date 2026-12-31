import AxialCopies.Unique

/-! The noise mismatch and the inverse predictor derivative use different conjugating matrices. Both identities are exact before any weak-field estimate. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]
open Filter Topology
open scoped Matrix.Norms.Operator
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PhysicalWindows (Coordinate)
open PatchGap (wrap rot coord slope rightRead vary)

theorem reverse_matrix (V : SU2) (M : Mat2) (c : Fin 3) :
    coord c (wrap V⁻¹ V⁻¹ (star M)) = -(∑ i, rot V⁻¹ c i * coord i M) := by
  rw [PatchGap.wrap_read]
  simp only [PatchGap.coord_star,mul_neg,Finset.sum_neg_distrib]

theorem reverse_mismatch (V q : SU2) (c : Fin 3) :
    coord c (fundamental (V⁻¹*q)) =
      -(∑ i, rot V⁻¹ c i * coord i (fundamental (V*q⁻¹))) := by
  rw [← reverse_matrix]
  have h : V⁻¹*q = V⁻¹*(V*q⁻¹)⁻¹*(V⁻¹)⁻¹ := by group
  rw [h]
  rfl

omit [NeZero n] in
theorem reverse_slope {Q : Config n → SU2} {U : Config n} {z : Coordinate n}
    (h : HasDerivAt (fun t => fundamental (Q (vary U z t))) (slope Q U z) 0) :
    HasDerivAt (fun t => fundamental ((Q (vary U z t))⁻¹)) (star (slope Q U z)) 0 :=
  PatchGap.adj.hasFDerivAt.comp_hasDerivAt _ h

omit [NeZero n] in
theorem reverse_derivative {Q : Config n → SU2} {U : Config n} {z : Coordinate n}
    (h : HasDerivAt (fun t => fundamental (Q (vary U z t))) (slope Q U z) 0) (c : Fin 3) :
    rightRead (fun V => (Q V)⁻¹) U c z =
      -(∑ i, rot (Q U)⁻¹ c i * rightRead Q U i z) := by
  have d : slope (fun V => (Q V)⁻¹) U z = star (slope Q U z) := (reverse_slope h).deriv
  simp only [rightRead,d]
  rw [← reverse_matrix,wrap,fund_inv,star_star,star_mul,star_star,← mul_assoc,
    fund_unitaryL,one_mul]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.reverse_matrix
#print axioms XuGap.AxialCopies.reverse_mismatch
#print axioms XuGap.AxialCopies.reverse_slope
#print axioms XuGap.AxialCopies.reverse_derivative
