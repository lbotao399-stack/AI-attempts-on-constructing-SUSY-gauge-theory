import SeaRecords.Orientation

/-! The two second rows retain the original measurable control and its constant. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {m l : MeasurableSpace (Field s × ℝ)}
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew

def pairedFamily (s : ActualU1ResidualStage) (f : Family s) : Family s :=
  fun U => partnerRow (f U)

def spinFamily (s : ActualU1ResidualStage) (f : Family s) : Family s :=
  fun U => spinRow (f U)

theorem paired_control (hf : Controlled s f A) : Controlled s (pairedFamily s f) A := by
  have h : Continuous (fun g : Row s.reference.geometry.n => partnerRow g) := by
    simp only [partnerRow,Matrix.mulVec,dotProduct]
    fun_prop
  refine ⟨h.measurable.comp hf.meas,fun U hu => ?_⟩
  rw [pairedFamily,← mate_norm,mate_conjugate,dual_norm]
  exact hf.bound U hu

theorem spin_control (hf : Controlled s f A) : Controlled s (spinFamily s f) A := by
  have h : Continuous (fun g : Row s.reference.geometry.n => spinRow g) := by
    simp only [spinRow,Matrix.mulVec,dotProduct]
    fun_prop
  refine ⟨h.measurable.comp hf.meas,fun U hu => ?_⟩
  rw [spinFamily,← mate_norm,right_spin,unit_length _ (by rw [actual_chir_star,actual_chir_sq]),
    dual_norm]
  exact hf.bound U hu

include hs in
theorem atom_nonpos (f : Family s) (U : Field s) (c : ℝ) :
    (chargeAt s f (pairedFamily s f) U c).re ≤ 0 := by
  by_cases he : chargeAt s f (pairedFamily s f) U c = 0
  · simp [he]
  have ha := atom_active hs he
  rw [charge_formula hs,pairedFamily,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
    projected_real ha]
  exact neg_nonpos.mpr (mul_nonneg (sea_nonneg s hs _) (mul_nonneg ha.2.1.le (sq_nonneg _)))

#print axioms XuGap.SeaRecords.pairedFamily
#print axioms XuGap.SeaRecords.spinFamily
#print axioms XuGap.SeaRecords.paired_control
#print axioms XuGap.SeaRecords.spin_control
#print axioms XuGap.SeaRecords.atom_nonpos

end XuGap.SeaRecords
