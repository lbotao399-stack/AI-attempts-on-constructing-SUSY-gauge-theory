import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! Actual MovingObserver Concentration(1)-(2). r=a^(1/512),
h=r^511, strong-action indicator ≤r^1032 Z. Native coordinate
roster has card=12(d/a)^4. Both terms on the SAME positive sea;
original Tilt gives ∫ Z||f K_m||²≤P on each coordinate, not
a separately tilted normalized probability. -/
namespace XuGap.ActualMovingTiltConcentration851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Ω I:Type}[MeasurableSpace Ω][Fintype I]
variable (μ:Measure Ω)[IsProbabilityMeasure μ]

def actualLowTrace (bad:I→Ω→Bool)(low:I→Ω→ℝ)(x:Ω):ℝ:=
  ∑ i:I,if bad i x then low i x else 0

theorem actualTiltTraceMean (bad:I→Ω→Bool)(low K Z:I→Ω→ℝ)
    (r d P:ℝ)(hr:0<r)(hd:0≤d)(hP:0≤P)
    (hcard:(Fintype.card I:ℝ)=12*d^4/r^2048)
    (h0:∀ i x,0≤low i x)(hK:∀ i x,0≤K i x)(hZ:∀ i x,0≤Z i x)
    (hdiag:∀ i x,low i x≤4*r^1022*K i x)
    (hbad:∀ i x,bad i x=true→1≤r^1032*Z i x)
    (hlowInt:Integrable (actualLowTrace bad low) μ)
    (hInt:∀ i,Integrable (fun x=>Z i x*K i x) μ)
    (hTilt:∀ i,∫ x,Z i x*K i x ∂μ≤P):
    (∫ x,actualLowTrace bad low x ∂μ)≤48*d^4*P*r^6:=by
  have hp:∀ x,actualLowTrace bad low x≤∑ i:I,4*r^2054*(Z i x*K i x):=by
    intro x
    unfold actualLowTrace
    apply Finset.sum_le_sum
    intro i _
    by_cases h:bad i x=true
    · rw [if_pos h]
      calc
        _≤4*r^1022*K i x:=hdiag i x
        _≤(4*r^1022*K i x)*(r^1032*Z i x):=by
          conv_lhs => rw [←mul_one (4*r^1022*K i x)]
          exact mul_le_mul_of_nonneg_left (hbad i x h) (by positivity [hK i x])
        _=_:=by ring
    · rw [if_neg h]
      positivity [hK i x,hZ i x]
  have hi:∀ i:I,Integrable (fun x=>4*r^2054*(Z i x*K i x)) μ:=fun i=>(hInt i).const_mul _
  have hsum:Integrable (fun x=>∑ i:I,4*r^2054*(Z i x*K i x)) μ:=
    integrable_finsetSum _ (fun i _=>hi i)
  calc
    _≤∫ x,∑ i:I,4*r^2054*(Z i x*K i x) ∂μ:=
      integral_mono_ae hlowInt hsum (Filter.Eventually.of_forall hp)
    _=∑ i:I,4*r^2054*(∫ x,Z i x*K i x ∂μ):=by
      rw [integral_finsetSum _ (fun i _=>hi i)]
      simp_rw [integral_const_mul]
    _≤∑ _i:I,4*r^2054*P:=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hTilt i) (by positivity))
    _=(Fintype.card I:ℝ)*(4*r^2054*P):=by simp [Finset.sum_const,nsmul_eq_mul]
    _=_:=by rw [hcard]; field_simp; ring

theorem actualTiltTraceRare (bad:I→Ω→Bool)(low:I→Ω→ℝ)
    (r d P:ℝ)(hr:0<r)
    (h0:∀ i x,0≤low i x)
    (hInt:Integrable (actualLowTrace bad low) μ)
    (hs:MeasurableSet {x|r^2<actualLowTrace bad low x})
    (hmean:(∫ x,actualLowTrace bad low x ∂μ)≤48*d^4*P*r^6):
    μ.real {x|r^2<actualLowTrace bad low x}≤48*d^4*P*r^4:=by
  let s: Set Ω:={x|r^2<actualLowTrace bad low x}
  have hlow:∀ x,0≤actualLowTrace bad low x:=by
    intro x
    unfold actualLowTrace
    exact Finset.sum_nonneg (fun i _=>by split <;> simp [h0])
  have hc:IntegrableOn (fun _ : Ω=>r^2) s μ:=integrable_const _
  have hp:∀ x∈s,r^2≤actualLowTrace bad low x:=fun x hx=>le_of_lt hx
  have hm:=setIntegral_mono_on hc hInt.integrableOn hs hp
  have he:(∫ _x in s,r^2 ∂μ)=μ.real s*r^2:=by simp [Measure.real,smul_eq_mul]
  rw [he] at hm
  have hwhole:(∫ x in s,actualLowTrace bad low x ∂μ)≤∫ x,actualLowTrace bad low x ∂μ:=
    setIntegral_le_integral hInt (Filter.Eventually.of_forall hlow)
  apply (le_of_mul_le_mul_right _ (by positivity : 0<r^2))
  calc
    _≤48*d^4*P*r^6:=(hm.trans hwhole).trans hmean
    _=_:=by ring
end
end XuGap.ActualMovingTiltConcentration851
#print axioms XuGap.ActualMovingTiltConcentration851.actualTiltTraceMean
#print axioms XuGap.ActualMovingTiltConcentration851.actualTiltTraceRare
