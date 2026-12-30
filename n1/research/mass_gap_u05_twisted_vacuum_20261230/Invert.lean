import TwistedVacuum.Planes
import TwistedVacuum.Permute

/-! Reflection pulls back a normal link from the previous slice and reverses it. -/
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


def paired (a : Fin 4) (l : Link n) : Link n :=
  (if l.2 = a then back a l.1 else reflect a l.1, l.2)

theorem paired_twice (a : Fin 4) : Function.Involutive (paired (n := n) a) := by
  rintro ⟨x, μ⟩
  by_cases e : μ = a <;> simp [paired,e,back_twice,reflect_twice]

def mirror (a : Fin 4) (V : Config n) : Config n :=
  fun e => if e.2 = a then (V (paired a e))⁻¹ else V (paired a e)

theorem mirror_law (a : Fin 4) : MeasurePreserving (mirror a) (linkMeasure n) (linkMeasure n) :=
  reverse_haar (fun l : Link n => l.2 = a) (Function.Involutive.toPerm _ (paired_twice a))

theorem mirror_cont (a : Fin 4) : Continuous (mirror (n := n) a) := by
  apply continuous_pi
  intro i
  unfold mirror
  by_cases h : i.2 = a
  · simp only [if_pos h]
    exact (continuous_apply _).inv
  · simp only [if_neg h]
    exact continuous_apply _

theorem mirror_tangent (a : Fin 4) (V : Config n) (x : Site n) {μ : Fin 4} (h : μ ≠ a) :
    mirror a V (x,μ) = V (reflect a x, μ) := by
  simp [mirror,paired,h]

theorem mirror_normal (a : Fin 4) (V : Config n) (x : Site n) :
    mirror a V (x,a) = (V (back a x, a))⁻¹ := by
  simp [mirror,paired]

#print axioms TwistedVacuum.paired
#print axioms TwistedVacuum.paired_twice
#print axioms TwistedVacuum.mirror
#print axioms TwistedVacuum.mirror_law
#print axioms TwistedVacuum.mirror_cont
#print axioms TwistedVacuum.mirror_tangent
#print axioms TwistedVacuum.mirror_normal

end TwistedVacuum
end
