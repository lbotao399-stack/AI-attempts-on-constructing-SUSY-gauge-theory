import PairedWords.Density
import PairedWords.Input
import PairedWords.Integral

/-! The complex, unnormalised integral in the full canonical occupation space. -/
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
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {J K : Type} [Fintype J] [Fintype K]
variable [NeZero n]

def integrand (P : Poly n a J) (Q : Poly n a K) (β u m : ℝ) (U : Config n) : ℂ :=
  (density β ∅ U : ℂ) * matrixValue P Q u m U

def pairedIntegral (P : Poly n a J) (Q : Poly n a K) (β u m : ℝ) : ℂ :=
  ∫ U, integrand P Q β u m U ∂linkMeasure n

theorem tame_integrand {P : Poly n a J} {Q : Poly n a K} (hp : P.Regular) (hq : Q.Regular)
    (β u m : ℝ) : Tame (integrand P Q β u m) := by
  have h := (tame_id (E := Config n)).act (Complex.continuous_ofReal.comp (density_cont β ∅))
  exact (h.pair (tame_value hp hq u m)).act (continuous_fst.mul continuous_snd)

theorem integrable_read {P : Poly n a J} {Q : Poly n a K} (hp : P.Regular) (hq : Q.Regular)
    (β u m : ℝ) : Integrable (integrand P Q β u m) (linkMeasure n) := by
  haveI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact (tame_integrand hp hq β u m).integrable _

theorem integrated (P : Poly n a J) (hp : P.Inside) (hr : P.Regular)
    (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ)
    (hi : ∀ g U, matrixValue P P u m (gauge ∅ g U) = matrixValue P P u m U) :
    ∃ t : ℝ, 0 ≤ t ∧ pairedIntegral P P β u m = (t : ℂ) := by
  apply observed hn a (tame_integrand hr hr β u m)
  · intro g U
    rw [integrand,integrand,density_change,hi]
  · intro U V
    rw [integrand,integrand,map_mul,Complex.conj_ofReal,swap P hp hn hu,density_swap hn hb a ∅ U V]
  · simp only [integrand,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact sample_gram P hp hn hb hu m

#print axioms PairedWords.integrand
#print axioms PairedWords.pairedIntegral
#print axioms PairedWords.tame_integrand
#print axioms PairedWords.integrable_read
#print axioms PairedWords.integrated

end PairedWords
end
