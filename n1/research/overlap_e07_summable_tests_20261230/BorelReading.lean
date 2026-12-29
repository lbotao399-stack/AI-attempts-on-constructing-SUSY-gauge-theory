import BorelAssignment
import VariationNorm

/-!
# The Fourier series as a reading on measurable sets

At every measurable set the sum has the prescribed separated readings.
It is unique in the density space. Convergence in this space controls
all partitions at once by the total-variation identity.
-/
noncomputable section
open MeasureTheory UnitAddTorus
namespace E07.Review
variable {W V : Type*} [MeasurableSpace W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {μ : Measure W} {p h : ℕ} {C : ℝ}

omit [CompleteSpace V] in
theorem retainedMode_mass (J : W → Jet p)
    (hd : ∀ w, IsJet (h + (p+1)) (J w))
    (hm : ∀ x, Measurable (fun w => J w [] x))
    (bound : ∀ w a, a.length ≤ h + (p+1) → ‖J w a‖ ≤ C)
    (v : Fin p → ℤ) (f : Lp V 1 μ) {S : Set W} (hS : MeasurableSet S) :
    densityMeasure (retainedMode μ J hd hm bound v f) S =
      ∫ w in S, (mFourierCoeff (J w []) v) • f w ∂μ := by
  rw [densityMeasure_apply _ hS]
  apply integral_congr_ae
  exact ae_restrict_of_ae (densityAction_ae (borel_coefficient J hm v)
    (fun w => jet_envelope (hd w) (bound w) v) f)

def readSet (μ : Measure W) (S : Set W) (hS : MeasurableSet S) : Lp V 1 μ →L[ℂ] V :=
  let lin : Lp V 1 μ →ₗ[ℂ] V := {
    toFun := fun f => densityMeasure f S
    map_add' := by
      intro f g
      simp only [densityMeasure_apply _ hS]
      rw [← integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
      exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
    map_smul' := by
      intro c f
      simp only [densityMeasure_apply _ hS,RingHom.id_apply,← integral_smul]
      exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f)) }
  lin.mkContinuous 1 (fun f => by
    have z := partition_bound f ({S} : Finset (Set W)) id (by simpa) (by simp)
    simpa [lin] using z)

omit [CompleteSpace V] in
theorem retained_series (J : W → Jet p)
    (hd : ∀ w, IsJet (h + (p+1)) (J w))
    (hm : ∀ x, Measurable (fun w => J w [] x))
    (bound : ∀ w a, a.length ≤ h + (p+1) → ‖J w a‖ ≤ C)
    (m : (Fin p → ℤ) → Lp V 1 μ)
    (summ : Summable (fun v => retainedMode μ J hd hm bound v (m v)))
    {S : Set W} (hS : MeasurableSet S) :
    HasSum (fun v => ∫ w in S, (mFourierCoeff (J w []) v) • m v w ∂μ)
      (densityMeasure (∑' v, retainedMode μ J hd hm bound v (m v)) S) := by
  have e := (readSet (V := V) μ S hS).hasSum summ.hasSum
  refine e.congr_fun fun v => ?_
  exact (retainedMode_mass J hd hm bound v (m v) hS).symm

#print axioms E07.Review.retainedMode_mass
#print axioms E07.Review.readSet
#print axioms E07.Review.retained_series
end E07.Review
