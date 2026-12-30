import SeaTranslations.Flip

/-! The reflected backward edge crosses the seam exactly when the original forward edge did, including side two. -/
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
variable {n : ℕ} [NeZero n]
open ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01

theorem seam_rule (c : Fin n) : c.val + 1 = n ↔ c + 1 = 0 := by
  rw [Fin.ext_iff,Fin.val_add,Fin.val_one',Nat.add_mod_mod,Fin.val_zero]
  by_cases e : c.val + 1 = n
  · simp [e]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem reverse_seam (μ : Fin 4) (x : Site n) :
    spinSeam (flipEnd μ x) μ = spinSeam x μ := by
  have e : coord (flipEnd μ x) μ = -(coord x μ + 1) - 1 := by
    fin_cases μ <;> rfl
  simp only [spinSeam,e,seam_rule,sub_add_cancel,neg_eq_zero]

theorem cross_seam {μ ν : Fin 4} (h : ν ≠ μ) (x : Site n) :
    spinSeam (reverseSite μ x) ν = spinSeam x ν := by
  have e : coord (reverseSite μ x) ν = coord x ν := by
    fin_cases μ <;> fin_cases ν <;> first | rfl | exact (h rfl).elim
  rw [spinSeam,e,spinSeam]

#print axioms XuGap.SeaTranslations.seam_rule
#print axioms XuGap.SeaTranslations.reverse_seam
#print axioms XuGap.SeaTranslations.cross_seam

end XuGap.SeaTranslations
