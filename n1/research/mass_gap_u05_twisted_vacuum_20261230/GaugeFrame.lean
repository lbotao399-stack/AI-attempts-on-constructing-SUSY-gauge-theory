import TwistedVacuum.Mixed
import TwistedVacuum.Transport
import TwistedVacuum.Ket

/-! On the filled and empty spin spaces the site gauge changes are real orthogonal. -/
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
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01

def gaugeFrame (g : Site n → SU2) : Op n :=
  blockShift (Equiv.refl (Site n)) fun x => fiberColor (adMatrix (g x))

omit [NeZero n] in
theorem frame_entry (g : Site n → SU2) (i j : Slot n) :
    gaugeFrame g i j =
      if j.1 = i.1 ∧ i.2.1 = j.2.1 then adMatrix (g i.1) i.2.2 j.2.2 else 0 := by
  by_cases h : j.1 = i.1 <;> by_cases e : i.2.1 = j.2.1 <;>
    simp [gaugeFrame,blockShift,h,e,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
      Matrix.one_apply]

omit [NeZero n] in
theorem frame_occupied (g : Site n → SU2) (i j : Slot n) (h : gaugeFrame g i j ≠ 0) :
    occupation i = occupation j := by
  rw [frame_entry] at h
  by_cases e : i.2.1 = j.2.1
  · simp [occupation,e]
  · exact False.elim (h (if_neg (fun s => e s.2)))

omit [NeZero n] in
theorem frame_real (g : Site n → SU2) : (gaugeFrame g)ᵀ = star (gaugeFrame g) := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.star_apply,frame_entry,adMatrix]
  split <;> simp

omit [NeZero n] in
theorem frame_in (g : Site n → SU2) : star (gaugeFrame g) * gaugeFrame g = 1 := by
  apply blockShift_unitaryL
  intro x
  rw [fiberColor_star,fiberColor_mul,adjoint_unitaryL,fiberColor_one]

omit [NeZero n] in
theorem frame_out (g : Site n → SU2) : gaugeFrame g * star (gaugeFrame g) = 1 := by
  apply blockShift_unitaryR
  intro x
  rw [fiberColor_star,fiberColor_mul,adjoint_unitaryR,fiberColor_one]

omit [NeZero n] in
theorem frame_commutes (g : Site n → SU2) (M : SpinM) :
    liftSpin M * gaugeFrame g = gaugeFrame g * liftSpin M := by
  rw [liftSpin_block,gaugeFrame,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_apply,fiber_spin_color_commute]

#print axioms TwistedVacuum.gaugeFrame
#print axioms TwistedVacuum.frame_entry
#print axioms TwistedVacuum.frame_occupied
#print axioms TwistedVacuum.frame_real
#print axioms TwistedVacuum.frame_in
#print axioms TwistedVacuum.frame_out
#print axioms TwistedVacuum.frame_commutes

end TwistedVacuum
end
