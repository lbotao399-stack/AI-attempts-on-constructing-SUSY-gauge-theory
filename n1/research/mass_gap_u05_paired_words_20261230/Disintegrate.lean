import PairedWords.Range
import TwistedVacuum.Halves

/-! Pointwise bounds allow evaluating a function on cleared, Haar-null seams. -/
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

omit [NeZero n] in
theorem join_integral (p : Link n → Prop) [DecidablePred p] {F : Config n → ℝ}
    (hc : Tame F) :
    (∫ U, ∫ V, F (stitch p U V) ∂linkMeasure n ∂linkMeasure n) =
    ∫ W, F W ∂linkMeasure n := by
  let t (z : Config n × Config n) := stitch p z.1 z.2
  let μ := linkMeasure n
  haveI : IsProbabilityMeasure μ := by unfold μ linkMeasure; infer_instance
  have h : MeasurePreserving t (μ.prod μ) μ := stitch_law p
  have hi : Integrable (fun z => F (t z)) (μ.prod μ) :=
    (hc.pull h.measurable).integrable _
  exact (integral_prod _ hi).symm.trans (mp_integral h hc.read)

theorem clear_integral (hn : EvenBox n) (a : Fin 4)
    {F : Config n → ℝ} (hc : Tame F)
    (hi : ∀ g U, F (gauge ∅ g U) = F U) :
    (∫ U, F (clear a U) ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n := by
  have inner (V : Config n) :
      (∫ U, F (stitch (hinge a) V U) ∂linkMeasure n) = ∫ U, F (clear a U) ∂linkMeasure n := by
    have e (U : Config n) : F (stitch (hinge a) V U) =
        F (clear a (gauge ∅ (fixing a V) U)) := by
      rw [← fix_crossing hn,hi]
    simp_rw [e]
    exact change_integral ∅ (fixing a V) (fun U => F (clear a U))
  have t := join_integral (hinge a) hc
  simp_rw [inner] at t
  simpa [linkMeasure] using t

theorem split_integral (hn : EvenBox n) (a : Fin 4)
    {F : Config n → ℝ} (hc : Tame F)
    (hi : ∀ g U, F (gauge ∅ g U) = F U) :
    (∫ U, ∫ V, F (paste a U V) ∂linkMeasure n ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n := by
  let H (U : Config n) := F (clear a U)
  have hh : Tame H := hc.pull (clear_cont a).measurable
  have e (U : Config n) : (∫ V, F (paste a U V) ∂linkMeasure n) =
      ∫ V, H (stitch (inside a) U V) ∂linkMeasure n := by
    have hm : Measurable (fun V => H (stitch (inside a) U V)) :=
      hh.read.comp ((stitch_cont (inside a)).comp (continuous_const.prodMk continuous_id)).measurable
    exact mp_integral (mirror_law a) hm
  simp_rw [e]
  exact (join_integral (inside a) hh).trans (clear_integral hn a hc hi)

#print axioms PairedWords.join_integral
#print axioms PairedWords.clear_integral
#print axioms PairedWords.split_integral

end PairedWords
end
