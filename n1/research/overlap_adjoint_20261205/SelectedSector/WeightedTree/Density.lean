import WeightedTree.Collar

/-! The U01 plaquette with its full collar and the product over the original six oriented channels are unchanged by arbitrary site gauge transformations. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
open ActualU1GaugeAdmissionU01
open ActualU1GaugeContinuityU01

theorem face (x : Site n) (i j : Fin 4) :
    plaquetteGroup (PatchGap.gauge g U) x i j = g x * plaquetteGroup U x i j * (g x)⁻¹ := by
  unfold plaquetteGroup PatchGap.gauge
  rw [ActualNativeAdditiveAxialCurl851.advance_comm x i j]
  group

theorem density : gaugeDensity β (PatchGap.gauge g U) = gaugeDensity β U := by
  unfold gaugeDensity
  refine Finset.prod_congr rfl (fun x _ => Finset.prod_congr rfl (fun i _ =>
    Finset.prod_congr rfl (fun j _ => ?_)))
  rw [← plaquette_group_matrix,← plaquette_group_matrix,face,weight]

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.face
#print axioms XuGap.WeightedTree.density
