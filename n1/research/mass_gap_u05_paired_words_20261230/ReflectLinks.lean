import TwistedVacuum.Halves

/-! Ordinary, periodic site gauge changes and both orientations of links. -/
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

theorem reflect_gauge (a : Fin 4) (g : Site n → SU2) (U : Config n) :
    mirror a (gauge ∅ g U) = gauge ∅ (g ∘ reflect a) (mirror a U) := by
  funext e
  rcases e with ⟨x,μ⟩
  by_cases h : μ = a
  · subst μ
    rw [mirror_normal]
    simp [TwistedVacuum.gauge,glue,mirror_normal,back_advance,← mul_assoc]
    rfl
  · rw [mirror_tangent _ _ _ h]
    simp [TwistedVacuum.gauge,glue,mirror_tangent _ _ _ h,reflect_transverse x (Ne.symm h)]

#print axioms PairedWords.reflect_gauge

end PairedWords
end
