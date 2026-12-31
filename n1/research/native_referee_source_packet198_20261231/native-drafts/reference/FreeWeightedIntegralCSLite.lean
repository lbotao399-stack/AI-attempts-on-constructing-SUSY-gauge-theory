import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual continuous weighted Cauchy–Schwarz used by the massless
annihilator estimate. The weight may vanish on a null set only;
we never divide by a positive mass or use a particle-number bound. -/
namespace FreeWeightedIntegralCSLite
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)

theorem unweighted_cs (u v:X→ℂ)
    (hu:AEStronglyMeasurable u μ) (hv:AEStronglyMeasurable v μ)
    (hU:Integrable(fun x=>‖u x‖^2) μ)
    (hV:Integrable(fun x=>‖v x‖^2) μ):
    ‖∫ x,conj(u x)*v x ∂μ‖^2≤
      (∫ x,‖u x‖^2 ∂μ)*(∫ x,‖v x‖^2 ∂μ):=by
  have mU:MemLp u (ENNReal.ofReal 2) μ:=by
    simpa using (memLp_two_iff_integrable_sq_norm hu).mpr hU
  have mV:MemLp v (ENNReal.ofReal 2) μ:=by
    simpa using (memLp_two_iff_integrable_sq_norm hv).mpr hV
  have hc:(2:ℝ).HolderConjugate 2:=by
    rw[Real.holderConjugate_iff]
    norm_num
  have h:=integral_mul_norm_le_Lp_mul_Lq hc mU mV
  have e:‖∫ x,conj(u x)*v x ∂μ‖≤∫ x,‖u x‖*‖v x‖ ∂μ:=by
    simpa[norm_mul,Complex.norm_conj] using norm_integral_le_integral_norm
      (f:=fun x=>conj(u x)*v x)(μ:=μ)
  simp only[Real.rpow_natCast] at h
  rw[show (1/2:ℝ)=1/2 by rfl,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at h
  have a:0≤∫ x,‖u x‖^2 ∂μ:=integral_nonneg(fun x=>sq_nonneg _)
  have b:0≤∫ x,‖v x‖^2 ∂μ:=integral_nonneg(fun x=>sq_nonneg _)
  calc
    _≤(Real.sqrt(∫ x,‖u x‖^2 ∂μ)*Real.sqrt(∫ x,‖v x‖^2 ∂μ))^2:=by
      gcongr
      exact e.trans h
    _=_:=by rw[mul_pow,Real.sq_sqrt a,Real.sq_sqrt b]

theorem weighted_cs (u v:X→ℂ)(w:X→ℝ)
    (hu:AEStronglyMeasurable u μ)(hv:AEStronglyMeasurable v μ)
    (hw:AEStronglyMeasurable w μ)(hp:∀ᵐ x ∂μ,0<w x)
    (hU:Integrable(fun x=>‖u x‖^2/w x) μ)
    (hV:Integrable(fun x=>w x*‖v x‖^2) μ):
    ‖∫ x,conj(u x)*v x ∂μ‖^2≤
      (∫ x,‖u x‖^2/w x ∂μ)*(∫ x,w x*‖v x‖^2 ∂μ):=by
  let a:=fun x=>u x/(Real.sqrt(w x):ℂ)
  let b:=fun x=>(Real.sqrt(w x):ℂ)*v x
  have ha:AEStronglyMeasurable a μ:=hu.div (Complex.continuous_ofReal.comp
    Real.continuous_sqrt).comp_aestronglyMeasurable hw
  have hb:AEStronglyMeasurable b μ:=((Complex.continuous_ofReal.comp
    Real.continuous_sqrt).comp_aestronglyMeasurable hw).mul hv
  have qa:(fun x=>‖a x‖^2)=ᵐ[μ](fun x=>‖u x‖^2/w x):=by
    filter_upwards[hp] with x hx
    dsimp[a]
    rw[norm_div,div_pow,Complex.norm_real,abs_of_nonneg(Real.sqrt_nonneg _),Real.sq_sqrt hx.le]
  have qb:(fun x=>‖b x‖^2)=ᵐ[μ](fun x=>w x*‖v x‖^2):=by
    filter_upwards[hp] with x hx
    dsimp[b]
    rw[norm_mul,mul_pow,Complex.norm_real,abs_of_nonneg(Real.sqrt_nonneg _),Real.sq_sqrt hx.le]
  have hc:(fun x=>conj(a x)*b x)=ᵐ[μ](fun x=>conj(u x)*v x):=by
    filter_upwards[hp] with x hx
    dsimp[a,b]
    rw[map_div,Complex.conj_ofReal]
    have h:(Real.sqrt(w x):ℂ)≠0:=by exact_mod_cast(Real.sqrt_pos.mpr hx).ne'
    field_simp[h]
  have h:=unweighted_cs μ a b ha hb (hU.congr qa.symm)(hV.congr qb.symm)
  rwa[integral_congr_ae hc,integral_congr_ae qa,integral_congr_ae qb] at h

#print axioms FreeWeightedIntegralCSLite.unweighted_cs
#print axioms FreeWeightedIntegralCSLite.weighted_cs
end
end FreeWeightedIntegralCSLite
