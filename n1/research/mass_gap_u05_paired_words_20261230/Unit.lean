import PairedWords.Prepared

/-! The denominator is the same integrated vacuum on the same finite box. -/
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
variable [NeZero n]

def identityObs (n : ℕ) (a : Fin 4) : Observable n a Unit :=
  ⟨fun _ _ => 1, fun _ => []⟩

theorem unit_supported (b : Bool) (a : Fin 4) : Supported b (identityObs n a) := by
  refine ⟨fun _ _ _ _ => rfl,fun _ => ⟨measurable_const,1,fun _ => norm_one.le⟩,?_⟩
  intro F _ g U
  simp [ordered,identityObs]

theorem vac_read (b : Bool) (a : Fin 4) (β u m : ℝ) :
    majorana b (identityObs n a) (identityObs n a) β u m = integralA n β u m := by
  simp only [majorana,identityObs,ordered,reversed,Fintype.sum_unique,List.map_nil,
    List.reverse_nil,List.prod_nil,map_one,one_smul,one_mul,prepared_eq,integralA,value]

theorem vac_nonnegative (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ integralA n β u m = (t : ℂ) := by
  rw [← vac_read false 0]
  exact majorana_plane (unit_supported false 0) hn hb hu m

#print axioms PairedWords.identityObs
#print axioms PairedWords.unit_supported
#print axioms PairedWords.vac_read
#print axioms PairedWords.vac_nonnegative

end PairedWords
end
