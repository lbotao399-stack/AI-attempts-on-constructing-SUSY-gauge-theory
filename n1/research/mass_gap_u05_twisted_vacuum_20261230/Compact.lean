import TwistedVacuum.Expectation

/-! Compact continuous kernels supply the integrability conditions. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {K : X → X → ℝ} {n : ℕ}
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]


theorem compact_integral (h : Continuous (Function.uncurry K)) :
    Integrable (Function.uncurry K) (μ.prod μ) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem compact_nonneg (hs : ∀ x y, K x y = K y x)
    (hc : Continuous (Function.uncurry K))
    (h : ∀ (r : ℕ) (v : Fin r → X), Positive (fun i j => K (v i) (v j))) :
    0 ≤ total μ K := by
  apply total_nonneg hs _ _ _ h
  · exact (hc.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro x
    exact (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (compact_integral hc).integral_prod_left

#print axioms TwistedVacuum.compact_integral
#print axioms TwistedVacuum.compact_nonneg

end TwistedVacuum
end
