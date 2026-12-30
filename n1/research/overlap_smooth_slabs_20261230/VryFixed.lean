import VryEnd

/-!
# Constant stages retain the fixed-pair hypotheses
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open SlabCoefficients SlabDensity SlabTrace InsertionEstimate
namespace MovingSlabs
variable {T : Theory}

theorem fixed {I : Type} {G : I → I → ℂ} {C : ℝ≥0 → I → I} {Q : Contacts T I}
    (v : ProbeRates G C Q) : ChangingRates G C Q := by
  intro V
  obtain ⟨j,k,o,D,t,y⟩ := v V
  refine ⟨j,k,o,D,t,fun g n => ?_⟩
  obtain ⟨a,b,h,p,q,r,s,u⟩ := y g n
  exact ⟨fun _ => a,fun _ => b,h,fun _ => p,fun _ => q,
    fun _ _ => cauchySeq_const _,fun _ _ => cauchySeq_const _,r,s,u⟩

#print axioms MovingSlabs.fixed
end MovingSlabs
