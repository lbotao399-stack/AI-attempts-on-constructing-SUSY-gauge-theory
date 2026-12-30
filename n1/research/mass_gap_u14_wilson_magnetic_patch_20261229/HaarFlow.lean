import WilsonPatch.HaarHeat

/-!
# Integration by parts along each of the three Pauli directions
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 425000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


def axial (i : Fin 3) (t : ℝ) (u : SU2) :=
  Real.cos t*scalar u - Real.sin t*vector i u

def tangent (i : Fin 3) (t : ℝ) (u : SU2) :=
  Real.sin t*scalar u + Real.cos t*vector i u

theorem continuous_axial (i : Fin 3) : Continuous (Function.uncurry (axial i)) :=
  ((Real.continuous_cos.comp continuous_fst).mul (continuous_scalar.comp continuous_snd)).sub
    ((Real.continuous_sin.comp continuous_fst).mul ((continuous_vector i).comp continuous_snd))

theorem continuous_tangent (i : Fin 3) : Continuous (Function.uncurry (tangent i)) :=
  ((Real.continuous_sin.comp continuous_fst).mul (continuous_scalar.comp continuous_snd)).add
    ((Real.continuous_cos.comp continuous_fst).mul ((continuous_vector i).comp continuous_snd))

theorem orbit_deriv (i : Fin 3) (t : ℝ) (u : SU2) :
    HasDerivAt (fun x => axial i x u) (-tangent i t u) t ∧
    HasDerivAt (fun x => tangent i x u) (axial i t u) t := by
  constructor
  · convert ((Real.hasDerivAt_cos t).mul_const (scalar u)).sub
      ((Real.hasDerivAt_sin t).mul_const (vector i u)) using 1
    unfold tangent
    ring
  · simpa [axial,tangent,sub_eq_add_neg] using
      ((Real.hasDerivAt_sin t).mul_const (scalar u)).add
        ((Real.hasDerivAt_cos t).mul_const (vector i u))

def flux (β : ℝ) (i : Fin 3) (t : ℝ) (u : SU2) :=
  Real.exp (β*(axial i t u - 1)) * tangent i t u

def drift (β : ℝ) (i : Fin 3) (t : ℝ) (u : SU2) :=
  Real.exp (β*(axial i t u - 1)) * (axial i t u - β*tangent i t u^2)

theorem drift_deriv (β : ℝ) (i : Fin 3) (t : ℝ) (u : SU2) :
    HasDerivAt (fun x => flux β i x u) (drift β i t u) t := by
  obtain ⟨h,p⟩ := orbit_deriv i t u
  convert (((h.sub_const 1).const_mul β).exp.mul p) using 1
  unfold drift
  ring

theorem drift_average (β : ℝ) (i : Fin 3) :
    (∫ u, heat β u * (scalar u - β*vector i u^2) ∂gaugeHaar) = 0 := by
  have f (t : ℝ) : Continuous (flux β i t) :=
    by
      have a := (continuous_const (y:=Real.cos t)).mul continuous_scalar
      have b := (continuous_const (y:=Real.sin t)).mul (continuous_vector i)
      have c := (continuous_const (y:=Real.sin t)).mul continuous_scalar
      have d := (continuous_const (y:=Real.cos t)).mul (continuous_vector i)
      exact ((continuous_const (y:=β)).mul ((a.sub b).sub (continuous_const (y:=(1:ℝ))))).rexp.mul
        (c.add d)
  have g : Continuous (Function.uncurry (drift β i)) :=
    ((continuous_const (y:=β)).mul ((continuous_axial i).sub (continuous_const (y:=(1:ℝ))))).rexp.mul
      ((continuous_axial i).sub ((continuous_const (y:=β)).mul ((continuous_tangent i).pow 2)))
  have h := group_deriv (f:=flux β i) (g:=drift β i) f g (drift_deriv β i) 0
  have e (t : ℝ) : (∫ u, flux β i t u ∂gaugeHaar) =
      ∫ u, heat β u * vector i u ∂gaugeHaar := by
    rw [←integral_mul_left_eq_self (μ:=gaugeHaar) (fun u => heat β u * vector i u) (turn i t)]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      simp only [heat,(rotate i t u).1,(rotate i t u).2]
      rfl
  simp_rw [e] at h
  simpa [drift,axial,tangent,heat] using h.unique (hasDerivAt_const (0:ℝ) _)

#print axioms XuGap.MagneticGrid.WilsonPatch.axial
#print axioms XuGap.MagneticGrid.WilsonPatch.tangent
#print axioms XuGap.MagneticGrid.WilsonPatch.continuous_axial
#print axioms XuGap.MagneticGrid.WilsonPatch.continuous_tangent
#print axioms XuGap.MagneticGrid.WilsonPatch.orbit_deriv
#print axioms XuGap.MagneticGrid.WilsonPatch.flux
#print axioms XuGap.MagneticGrid.WilsonPatch.drift
#print axioms XuGap.MagneticGrid.WilsonPatch.drift_deriv
#print axioms XuGap.MagneticGrid.WilsonPatch.drift_average

end XuGap.MagneticGrid.WilsonPatch
