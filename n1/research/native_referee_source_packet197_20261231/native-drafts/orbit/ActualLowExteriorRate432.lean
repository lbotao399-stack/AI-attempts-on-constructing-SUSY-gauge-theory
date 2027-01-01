import ActualLocalStressFlux432
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Literal low stress exterior source. Positive-mass spectral
tail, actual radial compensation of the allowed massless Hessian,
and compact shell scaling. No gap. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section

/-- Actual positive-mass stress spectral energy moment from (16):
after the radial p integral, E^4 d^3p/E is bounded by 4π E^5 dE.
This evaluates the exact Gamma factor, rather than an asserted
large-distance power. -/
theorem actualEnergyMomentFive (t : ℝ) (ht : 0<t) :
    ∫ E : ℝ in Set.Ioi 0, E^5 * Real.exp (-(t*E)) =
      120 * t^(-6:ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=6) (by norm_num) ht
  have hg : Real.Gamma 6=120 := by
    simpa using Real.Gamma_nat_eq_factorial 5
  rw [hg] at h
  have hh : (1/t:ℝ)^(6:ℝ)=t^(-6:ℝ) := by
    rw [one_div,Real.inv_rpow ht.le,Real.rpow_neg ht.le]
  rw [hh] at h
  simpa only [show (6:ℝ)-1=5 by norm_num,Real.rpow_natCast,mul_comm] using h

/-- Exact radial majorant for the actual massive spectral tensor.
The actual shell dispersion E≥m gives the e^{-tm} reserve;
the radial Jacobian sqrt(E²−m²)≤E supplies the fifth moment. -/
theorem actualMassiveKernelBound (t m E : ℝ) (ht : 0<t)
    (hm : 0≤m) (hE : m≤E) :
    E^4*Real.sqrt (E^2-m^2)*Real.exp (-(2*t*E)) ≤
      Real.exp (-(t*m))*(E^5*Real.exp (-(t*E))) := by
  have hEn : 0≤E := hm.trans hE
  have hs : Real.sqrt (E^2-m^2) ≤ E := calc
    _ ≤ Real.sqrt (E^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m])
    _ = E := Real.sqrt_sq hEn
  have he : Real.exp (-(2*t*E)) ≤
      Real.exp (-(t*m))*Real.exp (-(t*E)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hE)]
  calc
    _ ≤ (E^4*E)*(Real.exp (-(t*m))*Real.exp (-(t*E))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (pow_nonneg hEn _)) he
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

/-- The actual positive-mass scalar measure after the m^{-4}
stress read weight. It need not be finite globally; the original
rest-frame lower read (15) gives one exponential moment and no
atom at m=0 on this selected part. Thus dominated convergence
gives the little-o factor in (16). -/
theorem actualPositiveMassTail (μ : Measure ℝ)
    (hpos : ∀ᵐ m ∂μ, 0<m)
    (hMoment : Integrable (fun m=>Real.exp (-m)) μ) :
    Tendsto (fun t : ℝ=>∫ m, Real.exp (-(t*m)) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (f:=fun _ : ℝ => (0:ℝ)) (fun m=>Real.exp (-m))
    (Eventually.of_forall fun t=> (by fun_prop : Continuous (fun m : ℝ=>Real.exp (-(t*m)))).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      filter_upwards [hpos] with m hm
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hm.le]))
    hMoment
    (by
      filter_upwards [hpos] with m hm
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hm))
  simpa using h

/-- Exact radial Hessian compensation (24), in literal four
coordinates. F∂, F Hess, P∂, P Hess are the first/second
derivatives of the actual radial cutoff and massless potential.
The hypothesis is the differentiated identity Xf=0,
not conservation alone. -/
theorem actualRadialHessianCompensation
    (ρ σ : Fin 4) (x df dP : Fin 4 → ℝ)
    (d2f d2P : Fin 4 → Fin 4 → ℝ)
    (P : ℝ) (hSym : d2f σ ρ=d2f ρ σ)
    (hrad : ∀ ν, x ρ*d2f σ ν-x σ*d2f ρ ν =
      (if ν=σ then df ρ else 0)-(if ν=ρ then df σ else 0)) :
    (∑ ν, df ν*(x ρ*d2P σ ν-x σ*d2P ρ ν)) =
      ((if σ=ρ then ∑ ν,df ν*dP ν else 0)+
        x ρ*(∑ ν,(d2f σ ν*dP ν+df ν*d2P σ ν))-
        d2f σ ρ*P-df ρ*dP σ) -
      ((if ρ=σ then ∑ ν,df ν*dP ν else 0)+
        x σ*(∑ ν,(d2f ρ ν*dP ν+df ν*d2P ρ ν))-
        d2f ρ σ*P-df σ*dP ρ) := by
  have hcancel : (∑ ν,(x ρ*d2f σ ν-x σ*d2f ρ ν)*dP ν) =
      df ρ*dP σ-df σ*dP ρ := by
    simp_rw [hrad,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
    simp
  have heq : ((if σ=ρ then ∑ ν,df ν*dP ν else 0):ℝ) =
      (if ρ=σ then ∑ ν,df ν*dP ν else 0) := by
    by_cases h : ρ=σ <;> simp [h,eq_comm]
  rw [heq,hSym]
  fin_cases ρ <;> fin_cases σ <;>
    simp [Fin.sum_univ_four] at hcancel ⊢ <;>
    linear_combination -hcancel

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualEnergyMomentFive
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualMassiveKernelBound
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualPositiveMassTail
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualRadialHessianCompensation
