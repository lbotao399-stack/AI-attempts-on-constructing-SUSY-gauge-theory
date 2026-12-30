import TwistedVacuum.Trace
import TwistedVacuum.Collar
import TwistedVacuum.Haar

/-! Positive type of the actual face weight. Both factors are kept. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01
variable {ι : Type} [Fintype ι]


def face (β : ℝ) (u v : SU2) : ℝ := plaquetteWeight β (fundamental (u⁻¹ * v))

theorem face_positive {β : ℝ} (h : 0 ≤ β) (x : ι → SU2) :
    Multiplier (fun i j => face β (x i) (x j)) :=
  (wilsonGram x h).mul (collarGram x)

theorem face_symm (β : ℝ) (u v : SU2) : face β u v = face β v u := by
  have E : traceReal (fundamental (u⁻¹ * v)) = traceReal (fundamental (v⁻¹ * u)) := by
    rw [fund_mul,fund_mul,fund_inv,fund_inv,dotTrace,dotTrace]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  unfold face plaquetteWeight
  rw [shifted,shifted,E]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

theorem face_left (β : ℝ) (g u v : SU2) : face β (g * u) (g * v) = face β u v := by
  simp [face, mul_assoc]

theorem face_right (β : ℝ) (g u v : SU2) : face β (u * g) (v * g) = face β u v := by
  haveI := rightHaar
  have E : traceReal (fundamental ((u * g)⁻¹ * (v * g))) =
      traceReal (fundamental (u⁻¹ * v)) := by
    simpa only [mul_inv_rev,mul_assoc] using trace_conj g (u⁻¹ * v)
  unfold face plaquetteWeight
  rw [shifted,shifted,E]
  congr 1
  rw [← integral_mul_right_eq_self (fun y => bump ((u*g)⁻¹ * y) * bump ((v*g)⁻¹ * y)) g]
  apply integral_congr_ae
  filter_upwards with y
  have k (a : SU2) : bump ((a*g)⁻¹ * (y*g)) = bump (a⁻¹ * y) := by
    have t : (a*g)⁻¹ * (y*g) = g⁻¹ * (a⁻¹ * y) * g := by simp only [mul_inv_rev, mul_assoc]
    unfold bump cutoffBump
    rw [t, trace_conj]
  rw [k,k]

#print axioms TwistedVacuum.face
#print axioms TwistedVacuum.face_positive
#print axioms TwistedVacuum.face_symm
#print axioms TwistedVacuum.face_left
#print axioms TwistedVacuum.face_right

end TwistedVacuum
end
