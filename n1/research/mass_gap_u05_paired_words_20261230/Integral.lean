import PairedWords.Integrate
import PairedWords.Disintegrate

/-! A bounded invariant observable reduces to its glued Hermitian kernel. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

theorem observed (hn : EvenBox n) (a : Fin 4) {F : Config n → ℂ}
    (hf : Tame F) (hi : ∀ g U, F (gauge ∅ g U) = F U)
    (hs : ∀ U V, conj (F (paste a U V)) = F (paste a V U))
    (hg : Tested (fun U V => (F (paste a U V)).re)) :
    ∃ t : ℝ, 0 ≤ t ∧ (∫ U, F U ∂linkMeasure n) = (t : ℂ) := by
  haveI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hr := hf.act Complex.continuous_re
  have hm := hf.act Complex.continuous_im
  have h := hf.integrable (linkMeasure n)
  refine ⟨∫ U, (F U).re ∂linkMeasure n,?_,Complex.ext ?_ ?_⟩
  · rw [← split_integral hn a hr (fun g U => congrArg Complex.re (hi g U))]
    exact measured_positive hg (hr.pull (paste_cont a).measurable)
  · rw [Complex.ofReal_re]
    exact (integral_re h).symm
  · rw [Complex.ofReal_im]
    refine (integral_im h).symm.trans ?_
    change (∫ U, (F U).im ∂linkMeasure n) = 0
    rw [← split_integral hn a hm (fun g U => congrArg Complex.im (hi g U))]
    apply measured_cancel (K := fun U V => (F (paste a U V)).im) _
      (hm.pull (paste_cont a).measurable)
    exact fun U V => (congrArg Complex.im (hs U V)).symm.trans (Complex.conj_im _)

#print axioms PairedWords.observed

end PairedWords
end
