import OriginalActualNativeCurvatureChord851
import Mathlib.Tactic

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators

/-- Actual first raw top group matrix expressed in its native
iPauli coefficients and its actual real scalar. -/
theorem actualRawTopFundamentalCurvature432 (U:SU2):
    fundamental U=(fundamental U 0 0).re • (1:Mat2)+
      ∑ a:Fin 3,(curvature U a:ℂ) • colorBasis a:=by
  let z:=fundamental U 0 0
  let w:=fundamental U 0 1
  have h:=fundamental_form U
  rcases colorCoeff_formula (fundamental U) with ⟨h0,h1,h2⟩
  unfold curvature
  rw [Fin.sum_univ_three,h0,h1,h2]
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colorBasis,Matrix.one_apply,Complex.ext_iff] <;> ring

/-- On the very weak actual plaquette branch the scalar is
the positive root; this is the exact k inverse used in
the short curvature emitter, not a global quaternion log. -/
theorem actualRawTopCurvaturePositiveInverse432(U:SU2)
    (hweak:chord U^2<2):
    fundamental U=(Real.sqrt (1-∑ a:Fin 3,(curvature U a)^2)) • (1:Mat2)+
      ∑ a:Fin 3,(curvature U a:ℂ) • colorBasis a:=by
  have hpos:0≤(fundamental U 0 0).re:=by
    linarith [chord_sq U]
  rw [curvature_sq]
  rw [show 1-(1-(fundamental U 0 0).re^2)=(fundamental U 0 0).re^2 by ring,
    Real.sqrt_sq hpos]
  exact actualRawTopFundamentalCurvature432 U

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRawTopFundamentalCurvature432
#print axioms Step17Source.Occupied.Marked.actualRawTopCurvaturePositiveInverse432
