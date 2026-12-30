import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact actual local-harmonic low-Pf vacuum floor. The determinant
sublevel theorem produces the fixed local good cube subset: volume
≥c/L^4 and physical two-quartet Pf ≥c a^4/L^4. The common high-density
score compares w(x)≥c w0 on that subset. Positive ordinary vacuum
integrates these same weights. No independently normalized source. -/
namespace XuGap.ActualHarmonicLocalVacuumFloor851
open MeasureTheory
noncomputable section
variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]

theorem actualLocalLowPfVacuumFloor
    (w d1 d2:Ω→ℝ)(w0 a c L:ℝ)(hw0:0≤w0)(ha:0<a)(hc:0<c)(hL:0<L)
    (good:Set Ω)(hg:MeasurableSet good)
    (hvol:c/L^4≤μ.real good)
    (hw:∀ x,0≤w x)
    (hW:∀ x∈good,c*w0≤w x)
    (hLow:∀ x∈good,c*a^4/L^4≤(d1 x)^2*(d2 x)^2)
    (hV:Integrable (fun x=>w x*(d1 x)^2*(d2 x)^2) μ):
    w0≤(∫ x,w x*(d1 x)^2*(d2 x)^2 ∂μ)*L^8/(c^3*a^4):=by
  let C:=c^2*w0*a^4/L^4
  have hC:0≤C:=by dsimp [C]; positivity
  have hp:∀ x∈good,C≤w x*(d1 x)^2*(d2 x)^2:=by
    intro x hx
    calc
      _=(c*w0)*(c*a^4/L^4):=by dsimp [C]; ring
      _≤w x*((d1 x)^2*(d2 x)^2):=mul_le_mul (hW x hx) (hLow x hx) (by positivity) (hw x)
      _=_:=by ring
  have hf:IntegrableOn (fun _ : Ω=>C) good μ:=integrable_const _
  have hm:=setIntegral_mono_on hf hV.integrableOn hg hp
  have hmass:(∫ _x in good,C ∂μ)=μ.real good*C:=by simp [Measure.real,smul_eq_mul]
  rw [hmass] at hm
  have hwhole:(∫ x in good,w x*(d1 x)^2*(d2 x)^2 ∂μ)≤∫ x,w x*(d1 x)^2*(d2 x)^2 ∂μ:=
    setIntegral_le_integral hV (Filter.Eventually.of_forall fun x=>by positivity [hw x])
  have hfloor:c^3*w0*a^4/L^8≤∫ x,w x*(d1 x)^2*(d2 x)^2 ∂μ:=by
    calc
      _=(c/L^4)*C:=by dsimp [C]; field_simp
      _≤μ.real good*C:=mul_le_mul_of_nonneg_right hvol hC
      _≤_:=hm.trans hwhole
  have hmul: c^3*w0*a^4≤(∫ x,w x*(d1 x)^2*(d2 x)^2 ∂μ)*L^8:=
    (div_le_iff₀ (by positivity : 0<L^8)).mp hfloor
  apply (le_div_iff₀ (by positivity : 0<c^3*a^4)).2
  calc
    w0*(c^3*a^4)=c^3*w0*a^4:=by ring
    _≤_:=hmul
end
end XuGap.ActualHarmonicLocalVacuumFloor851
#print axioms XuGap.ActualHarmonicLocalVacuumFloor851.actualLocalLowPfVacuumFloor
