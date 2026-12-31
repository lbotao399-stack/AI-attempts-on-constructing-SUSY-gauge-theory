import BoundaryWords.Pasting
import BoundaryWords.Marks
import PairedWords.Plane

/-! Gauge fixing and swapping the two halves kill the imaginary part. No positivity of the extra mark is assumed. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {J K : Type} [Fintype J] [Fintype K] {m : ℝ} {w : Config n → ℝ}

theorem real_swapped (hn : EvenBox n) (a : Fin 4) {F : Config n → ℂ}
    (hf : Tame F) (hi : ∀ g U, F (gauge ∅ g U) = F U)
    (hs : ∀ U V, conj (F (paste a U V)) = F (paste a V U)) :
    (∫ U, F U ∂linkMeasure n).im = 0 := by
  haveI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hm := hf.act Complex.continuous_im
  refine (integral_im (hf.integrable (linkMeasure n))).symm.trans ?_
  change (∫ U, (F U).im ∂linkMeasure n) = 0
  rw [← split_integral hn a hm (fun g U => congrArg Complex.im (hi g U))]
  apply measured_cancel (K := fun U V => (F (paste a U V)).im) _
    (hm.pull (paste_cont a).measurable)
  exact fun U V => (congrArg Complex.im (hs U V)).symm.trans (Complex.conj_im _)

def markedPair (w : Config n → ℝ) (P : Poly n a J) (Q : Poly n a K) (β u m : ℝ) :=
  ∫ U, (w U:ℂ) * integrand P Q β u m U ∂linkMeasure n

omit [NeZero n] in
theorem tame_product (c : Continuous w) {f : Config n → ℂ} (h : Tame f) :
    Tame (fun U => (w U:ℂ) * f U) := by
  have r := (tame_id (E:=Config n)).act (Complex.continuous_ofReal.comp c)
  exact (r.pair h).act (continuous_fst.mul continuous_snd)

theorem pair_real (hn : EvenBox n) {P : Poly n a J} (hp : Admitted P) (h : SymmetricMark a w)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) : (markedPair w P P β u m).im = 0 := by
  apply real_swapped hn a (tame_product h.continuous (tame_integrand hp.bounded hp.bounded β u m))
  · intro g U
    rw [h.gauge_eq,integrand,integrand,density_change,gauge_reading P P hp.invariant hp.invariant]
  · intro U V
    have e : w (paste a V U) = w (paste a U V) := by
      rw [← paste_swap hn,h.mirror_eq]
    rw [map_mul,Complex.conj_ofReal,e,integrand,integrand,map_mul,Complex.conj_ofReal,
      PairedWords.swap P hp.inside hn hu,density_swap hn hb a ∅ U V]

#print axioms BoundaryWords.real_swapped
#print axioms BoundaryWords.markedPair
#print axioms BoundaryWords.tame_product
#print axioms BoundaryWords.pair_real

end BoundaryWords
end
