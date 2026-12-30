import TwistedVacuum.Planes
import TwistedVacuum.Transform
import TwistedVacuum.PairLaw

/-! Gauge-fix both planes on the literal product measure, with no division. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]


def clear (a : Fin 4) (U : Config n) : Config n :=
  stitch (hinge a) 1 U

def fixing (a : Fin 4) (V : Config n) : Site n → SU2 :=
  fun x => if border a x then (V (x,a))⁻¹ else 1

theorem fix_crossing (hn : EvenBox n) (a : Fin 4) (S : Axes) (V U : Config n) :
    gauge S (fixing a V) (stitch (hinge a) V U) = clear a (gauge S (fixing a V) U) := by
  ext1 e
  rcases e with ⟨x,μ⟩
  simp only [gauge, clear, stitch]
  by_cases h : hinge a (x,μ)
  · obtain ⟨e,b⟩ := h
    change μ = a at e
    subst μ
    have hn' := next_interior hn b
    simp [hinge,fixing,b,hn']
  · simp only [if_neg h]

theorem fixed_integral (hn : EvenBox n) (a : Fin 4) (S : Axes)
    {F : Config n → ℝ} (hc : Continuous F)
    (hi : ∀ (g : Site n → SU2) (U : Config n), F (gauge S g U) = F U) :
    (∫ U, F (clear a U) ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n := by
  have inner (V : Config n) :
      (∫ U, F (stitch (hinge a) V U) ∂linkMeasure n) = ∫ U, F (clear a U) ∂linkMeasure n := by
    have e (U : Config n) : F (stitch (hinge a) V U) =
        F (clear a (gauge S (fixing a V) U)) := by
      rw [← fix_crossing hn,hi]
    simp_rw [e]
    exact change_integral S (fixing a V) (fun U => F (clear a U))
  have t := stitch_integral (ρ := gaugeHaar) (hinge a) hc
  change (∫ V, ∫ U, F (stitch (hinge a) V U) ∂linkMeasure n ∂linkMeasure n) = _ at t
  simp_rw [inner] at t
  simpa [linkMeasure] using t

#print axioms TwistedVacuum.clear
#print axioms TwistedVacuum.fixing
#print axioms TwistedVacuum.fix_crossing
#print axioms TwistedVacuum.fixed_integral

end TwistedVacuum
end
