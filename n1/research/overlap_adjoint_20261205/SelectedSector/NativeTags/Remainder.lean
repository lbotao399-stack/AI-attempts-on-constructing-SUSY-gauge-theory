import NativeTags.Cancel

/-! The exact Wilson chord increment consists of a squared relative rotation, two cancelling endpoint differences and one triple product. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851
open scoped Matrix Matrix.Norms.L2Operator

open PatchGap (scalar scalar_read scalar_one)
open AxialCopies (distance relative)

theorem scalar_norm (M : Mat2) : |scalar M| ≤ ‖M‖ := by
  have a (i : Fin 2) := (Complex.abs_re_le_norm (M i i)).trans (BareBound.coordinate M i i)
  change |traceReal M / 2| ≤ ‖M‖
  simp only [traceReal,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Complex.add_re]
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (a 0)).1,(abs_le.mp (a 0)).2,
    (abs_le.mp (a 1)).1,(abs_le.mp (a 1)).2])

def errorTerm (p q u : SU2) :=
  scalar ((fundamental p - fundamental q) * (fundamental u - 1) * (fundamental q⁻¹ - 1))

theorem value (u : SU2) : chord u^2 = 2 - 2*scalar (fundamental u) := by
  rw [scalar_read,chord_sq]

theorem increment (p q u : SU2) :
    chord (p*u*q⁻¹)^2 - chord u^2 =
      chord (p*q⁻¹)^2 + (chord (p*u)^2 - chord (q*u)^2) -
      (chord p^2 - chord q^2) - 2*errorTerm p q u := by
  have h : fundamental q * fundamental u * fundamental q⁻¹ = PatchGap.wrap q q (fundamental u) := by
    rw [PatchGap.wrap,fund_inv]
  have r := PatchGap.scalar_frame q (fundamental u)
  have a : fundamental q * fundamental q⁻¹ = 1 := by rw [fund_inv,fund_unitaryR]
  simp only [value,errorTerm,fund_mul,sub_mul,mul_sub,mul_one,a,h,map_sub,r,scalar_one]
  ring

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.scalar_norm
#print axioms XuGap.NativeTags.errorTerm
#print axioms XuGap.NativeTags.value
#print axioms XuGap.NativeTags.increment
