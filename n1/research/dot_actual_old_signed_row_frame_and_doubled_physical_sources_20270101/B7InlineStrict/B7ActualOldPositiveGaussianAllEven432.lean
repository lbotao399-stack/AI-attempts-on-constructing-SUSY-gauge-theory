import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! Exact all finite even moments of the centered positive
one-dimensional Gaussian, used for numbered marked ratios.
No independent-coordinate assumption. -/
namespace Step17Source.Occupied.Marked
open Real Set MeasureTheory
open scoped BigOperators
noncomputable section

def actualOldGaussianEvenMomentNumber432(k:ℕ):ℝ:=∏j∈Finset.range k,(2*(j:ℝ)+1)

theorem actualOldGammaHalfMomentNumber432(k:ℕ):
    Real.Gamma ((k:ℝ)+1/2)=actualOldGaussianEvenMomentNumber432 k/(2:ℝ)^k*
      Real.Gamma (1/2):=by
  induction k with
  | zero=>simp [actualOldGaussianEvenMomentNumber432]
  | succ k ih=>
    rw [Nat.cast_succ,show (k:ℝ)+1+1/2=((k:ℝ)+1/2)+1 by ring,
      Real.Gamma_add_one (by positivity),ih,pow_succ]
    simp only [actualOldGaussianEvenMomentNumber432,Finset.prod_range_succ]
    field_simp <;> ring

theorem actualOldPositiveGaussianEvenIntegral432 (b:ℝ)(hb:0<b)(k:ℕ):
    (∫ x : ℝ, x^(2*k)*Real.exp (-b*x^2))=
      actualOldGaussianEvenMomentNumber432 k/(2:ℝ)^k*b⁻¹^k*
        Real.sqrt (Real.pi/b):=by
  let f:=fun x:ℝ=>x^(2*k)*Real.exp (-b*x^2)
  have hf:Integrable f:=by
    have hh:=integrable_rpow_mul_exp_neg_mul_sq hb (s:=((2*k:ℕ):ℝ)) (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _))
    simp only [Real.rpow_natCast] at hh
    exact hh
  have hEven:∫ x : ℝ in Iic 0,f x=∫ x : ℝ in Ioi 0,f x:=by
    calc
      _=∫ x : ℝ in Ioi 0,f (-x):=by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
      _=_:=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have h:(-x)^(2*k)=x^(2*k):=by rw [pow_mul,pow_mul,neg_sq]
        simp [f,h]
  have hfull:∫ x : ℝ,f x=2*(∫ x : ℝ in Ioi 0,f x):=by
    rw [←integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hf,compl_Ioi,hEven]
    ring
  have hHalf:∫ x : ℝ in Ioi 0,f x=
      b^(-(k:ℝ)+(-1/2))*(1/2)*Real.Gamma ((k:ℝ)+1/2):=by
    have hh:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*k:ℕ):ℝ))
      (by norm_num) (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _)) hb
    have hn:(-(((2*k:ℕ):ℝ)+1))/2=-(k:ℝ)+(-1/2):=by push_cast;ring
    have hn':(((2*k:ℕ):ℝ)+1)/2=(k:ℝ)+1/2:=by push_cast;ring
    rw [hn,hn'] at hh
    simp only [Real.rpow_natCast,Real.rpow_two] at hh
    exact hh
  change ∫ x : ℝ,f x=_
  rw [hfull,hHalf,actualOldGammaHalfMomentNumber432,Real.Gamma_one_half_eq,Real.sqrt_div Real.pi_pos.le,
    Real.rpow_add hb,Real.rpow_neg hb.le,Real.rpow_natCast]
  have hh:b^(-1/2:ℝ)=(Real.sqrt b)⁻¹:=by
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hb.le,←Real.sqrt_eq_rpow]
  rw [hh]
  rw [inv_pow]
  field_simp [hb.ne', (Real.sqrt_pos.2 hb).ne'] <;> ring

theorem actualOldPositiveGaussianEvenNormalized432(v:ℝ)(hv:0<v)(k:ℕ):
    (∫ x : ℝ,x^(2*k)*Real.exp (-(2*v)⁻¹*x^2)/Real.sqrt (Real.pi/(2*v)⁻¹))=
      actualOldGaussianEvenMomentNumber432 k*v^k:=by
  have hb:0<(2*v)⁻¹:=by positivity
  rw [integral_div,actualOldPositiveGaussianEvenIntegral432 _ hb]
  have h:Real.sqrt (Real.pi/(2*v)⁻¹)≠0:=by positivity
  rw [inv_inv,mul_pow]
  field_simp [h,hv.ne'] <;> ring

end
end Step17Source.Occupied.Marked
