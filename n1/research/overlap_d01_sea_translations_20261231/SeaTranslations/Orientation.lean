import SeaTranslations.Basis

/-! Preserve the actual ordered Pfaffian, including its phase, by calibrating on the empty charge matrix. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ}

open ActualU2VacuumSign ActualU2ChargeOrientation

def PreservesCharge (b : BasisMove n) : Prop :=
  (star b.V)ᵀ * charge = charge * b.V

theorem change_pf [NeZero n] {b : BasisMove n} (h : PreservesCharge b) (X : Op n) :
    pfaffianOrdered (slotCount n) (orderedMatrix (charge * b.actOp X)) =
      (orderedMatrix (star b.V)).det *
        pfaffianOrdered (slotCount n) (orderedMatrix (charge * X)) := by
  unfold PreservesCharge at h
  rw [← pf_congr_even (slotCount_even n),← ordered_transpose,← ordered_mul,
    ← ordered_mul,← mul_assoc (star b.V)ᵀ charge,h]
  rw [mul_assoc charge b.V X,mul_assoc charge (b.V * X) (star b.V)]
  rfl

theorem orientation_one (g : Geometry) {b : BasisMove g.n} (h : PreservesCharge b) :
    (orderedMatrix (star b.V)).det = 1 := by
  have e := change_pf h 1
  rw [b.act_one,mul_one] at e
  have p := actual_reference_charge_positive g
  have nz : pfaffianOrdered (slotCount g.n) (orderedMatrix (charge (n := g.n))) ≠ 0 := by
    intro hz
    rw [hz,Complex.zero_re] at p
    exact lt_irrefl _ p
  exact mul_right_cancel₀ nz (e.symm.trans (one_mul _).symm)

theorem vacuum_move (g : Geometry) {b : BasisMove g.n} (h : PreservesCharge b)
    {U W : Config g.n} {m : ℝ} (e : b.actOp (massive U m) = massive W m) :
    vacuum W m = vacuum U m := by
  rw [vacuum,majoranaMatrix,← e,change_pf h,orientation_one g h,one_mul]
  rfl

#print axioms XuGap.SeaTranslations.PreservesCharge
#print axioms XuGap.SeaTranslations.change_pf
#print axioms XuGap.SeaTranslations.orientation_one
#print axioms XuGap.SeaTranslations.vacuum_move

end XuGap.SeaTranslations
