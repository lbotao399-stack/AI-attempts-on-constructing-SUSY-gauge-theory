import ActualNativeSU2HaarRotorCoordinates
import XuGap.WardCollar
import XuGap.ActualU03StartupCollarPos948

/-! Actual original collar normalization, on the literal same
native gaugeHaar. The autocorrelation difference-square identity
is exact on the whole compact group. The slope is defined by the
actual rotor bump derivative quadratic, not by a fitted parameter.
The second derivative LIMIT identification uses the mathematical
collar-slope note and is not asserted as a native theorem here. -/
noncomputable section
namespace XuGap.ActualNativeCollarCompensatedStartup
open MeasureTheory Matrix
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualNativeSU2HaarRotorCoordinates
open XuGap.ActualU03StartupGaugeDensity948 XuGap.ActualU03StartupCollarPos948
open XuGap.Measured

def originalBumpOnSU2 (u:SU2):ℝ:=cutoffBump (fundamental u)

def actualBumpRadial (x:ℝ):ℝ:=
  expNegInvGlue (1-(240:ℝ)^2*(2-2*x))

theorem originalBumpRadial (u:SU2):
    originalBumpOnSU2 u=actualBumpRadial (q0 u):=by
  unfold originalBumpOnSU2 actualBumpRadial
  rw [glue_bump]
  unfold q0
  congr 2
  ring

theorem originalBumpOnSU2_continuous:Continuous originalBumpOnSU2:=
  cutoffBump_continuous.comp fundamental_continuous

theorem actualBumpRadial_smooth:ContDiff ℝ 2 actualBumpRadial:=by
  unfold actualBumpRadial
  exact (expNegInvGlue.contDiff (n:=2)).comp (by fun_prop)

theorem actualBumpRotorDerivative (u:SU2)(b:Fin 3):
    HasDerivAt (fun t:ℝ=>originalBumpOnSU2 (colorCurve b t*u))
      (-(qb u b)*deriv actualBumpRadial (q0 u)) 0:=by
  have hc:=((Real.hasDerivAt_cos 0).mul_const (q0 u)).sub
    ((Real.hasDerivAt_sin 0).mul_const (qb u b))
  have hd:HasDerivAt (fun t:ℝ=>q0 (colorCurve b t*u)) (-(qb u b)) 0:=by
    simp_rw [actual_q0_rotor]
    simpa using hc
  have hb:HasDerivAt actualBumpRadial (deriv actualBumpRadial (q0 u)) (q0 u):=
    (actualBumpRadial_smooth.differentiable (by norm_num) (q0 u)).hasDerivAt
  have he:=hb.comp 0 hd
  simpa [Function.comp_def,color_zero,one_mul,originalBumpRadial,mul_comm] using he

theorem actualCollarOnGroup (u:SU2):
    collar (fundamental u)=
      ∫v:SU2,originalBumpOnSU2 v*originalBumpOnSU2 (u⁻¹*v) ∂gaugeHaar:=by
  unfold collar originalBumpOnSU2
  simp_rw [fund_mul,fund_inv]

theorem actualCollarIdentitySquare:
    collar (1:Mat2)=∫v:SU2,(originalBumpOnSU2 v)^2 ∂gaugeHaar:=by
  simp [collar,originalBumpOnSU2,pow_two]

/-- A true Haar identity, no second derivative interchange.
This supplies the exact finite difference for the actual
collar slope limit at the original physical regulator. -/
theorem actualCollarDifferenceSquare (u:SU2):
    (∫v:SU2,(originalBumpOnSU2 v-originalBumpOnSU2 (u⁻¹*v))^2 ∂gaugeHaar)=
      2*(collar (1:Mat2)-collar (fundamental u)):=by
  let f:=originalBumpOnSU2
  let g:=fun v:SU2=>originalBumpOnSU2 (u⁻¹*v)
  have hf:Continuous f:=originalBumpOnSU2_continuous
  have hg:Continuous g:=hf.comp (continuous_const.mul continuous_id)
  have hfi:Integrable (fun v=>f v^2) gaugeHaar:=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi:Integrable (fun v=>g v^2) gaugeHaar:=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm:Integrable (fun v=>f v*g v) gaugeHaar:=
    (hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htrans:(∫v:SU2,g v^2 ∂gaugeHaar)=∫v:SU2,f v^2 ∂gaugeHaar:=
    integral_mul_left_eq_self (fun v:SU2=>f v^2) u⁻¹
  change (∫v:SU2,(f v-g v)^2 ∂gaugeHaar)=_
  simp_rw [sub_sq]
  rw [integral_add (hfi.sub (hm.const_mul _)) hgi,
    integral_sub hfi (hm.const_mul _),integral_const_mul,htrans,
    actualCollarIdentitySquare,actualCollarOnGroup]
  change (∫v:SU2,f v^2 ∂gaugeHaar)-2*(∫v:SU2,f v*g v ∂gaugeHaar)+
    (∫v:SU2,f v^2 ∂gaugeHaar)=
      2*((∫v:SU2,f v^2 ∂gaugeHaar)-(∫v:SU2,f v*g v ∂gaugeHaar))
  ring

/-- Native explicit energy expression for the fixed
collar slope, in one native color rotor axis. The physical
coordinate T_a=-iPauli/2 is different by its exact factor. -/
def actualCollarSlope :ℝ:=
  (∫v:SU2,((qb v 0)*deriv actualBumpRadial (q0 v))^2 ∂gaugeHaar)/
    (2*collar (1:Mat2))

theorem actualCollarSlope_nonnegative:0≤actualCollarSlope:=by
  exact div_nonneg (integral_nonneg fun _=>sq_nonneg _) (by
    positivity [literal_collar_one_positive])

def actualChordSquared (A:Mat2):ℝ:=2-traceReal A
def actualCompensatedCollar (A:Mat2):ℝ:=
  collar A / collar (1:Mat2) * Real.exp (actualCollarSlope*actualChordSquared A)

theorem actualStartupCompensatedFactor (β:ℝ)(A:Mat2):
    plaquetteWeight β A/startupScalar β=
      Real.exp (-(β+2*actualCollarSlope)/2*actualChordSquared A)*
        actualCompensatedCollar A:=by
  unfold plaquetteWeight startupScalar actualCompensatedCollar actualChordSquared
  rw [show -(β+2*actualCollarSlope)/2*(2-traceReal A)=
    ((β/2)*traceReal A-β)-actualCollarSlope*(2-traceReal A) by ring,
    Real.exp_sub,Real.exp_sub]
  have hp:collar (1:Mat2)≠0:=literal_collar_one_positive.ne'
  field_simp [hp,Real.exp_ne_zero]
  ring

theorem actualStartupCompensatedGauge {n:ℕ}[NeZero n](β:ℝ)(U:Config n):
    gaugeDensity β U=
      (startupScalar β)^(6*n^4)*
      ∏x:Site n,∏μ:Fin 4,∏ν:Fin 4,
        if μ<ν then
          Real.exp (-(β+2*actualCollarSlope)/2*actualChordSquared (plaquette U x μ ν))*
            actualCompensatedCollar (plaquette U x μ ν)
        else 1:=by
  rw [literal_startup_gauge_unconditional]
  unfold startupGauge
  simp_rw [actualStartupCompensatedFactor]

end XuGap.ActualNativeCollarCompensatedStartup
#print axioms XuGap.ActualNativeCollarCompensatedStartup.actualCollarDifferenceSquare
#print axioms XuGap.ActualNativeCollarCompensatedStartup.actualStartupCompensatedGauge
