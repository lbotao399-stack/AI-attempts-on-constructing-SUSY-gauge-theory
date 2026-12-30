import TwistedVacuum.Vacuum
import TwistedVacuum.Bridge

/-! A shared family of channels for the two actual microscopic heat readings at every axis. -/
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
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

omit [NeZero n] in
theorem sign_untwisted (S : Axes) (a : Fin 4) :
    doubledSign (edgeSign (n := n) (a := a) (S.erase a)) = fun _ => 1 := by
  funext l
  simp [doubledSign,edgeSign,seamCoeff]

theorem heat_plain (hn : EvenBox n) (a : Fin 4) {u : ℝ} (hu : 0 ≤ u) (m : ℝ)
    (S : Axes) (U V : Config n) :
    physicalWeight u m (S.erase a) (paste a U V) =
      amplitude (localDrift (restricted a S) u) (scatter edgeVector u) (enter a)
        (leave a m) occHalf U V := by
  have he : restricted (n := n) a (S.erase a) = restricted a S := by
    funext W
    exact source_repeat a S W
  rw [pasted_heat hn a hu m,he,sign_untwisted,twisted_one]

theorem paired_weight (hn : EvenBox n) (S : Axes) (a : Fin 4) (ha : a ∈ S)
    {u : ℝ} (hu : 0 ≤ u) (m : ℝ) :
    PairedAt (n := n) a (physicalWeight u m (S.erase a)) (physicalWeight u m S) := by
  refine ⟨State (Mode n a),Bool × ColorChannel n a,inferInstance,inferInstance,
    inferInstance,inferInstance,localDrift (restricted a S) u,scatter edgeVector u,
    enter a,leave a m,occHalf,(fun j => j.2.1),(fun j => j.2.2.2.2),heat_plain hn a hu m S,?_⟩
  intro U V
  have e : doubledSign (edgeSign (n := n) (a := a) S) =
      fun j => thermalSign a j.2.1 j.2.2.2.2 := by
    funext j
    simp [doubledSign,edgeSign,seamCoeff,ha]
  rw [pasted_heat hn a hu m,e]

#print axioms TwistedVacuum.sign_untwisted
#print axioms TwistedVacuum.heat_plain
#print axioms TwistedVacuum.paired_weight

end TwistedVacuum
end
