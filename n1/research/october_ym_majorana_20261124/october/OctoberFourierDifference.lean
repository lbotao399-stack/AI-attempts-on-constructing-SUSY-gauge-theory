-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.Films.LeadingRay

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Lattice Function Filter Asymptotics
open scoped Topology

/-- Three equally spaced real samples recover the actual transverse Taylor
    coefficient; a constant or linear background does not affect the test. -/
theorem ray_second_difference {f : Track → ℂ} (analytic : AnalyticAt ℝ f 0) (x : Track) :
    Tendsto (fun t : ℝ => (f (t • ((2:ℝ) • x)) - 2*f (t • x) + f 0)/(t:ℂ)^2)
      cutRay (𝓝 (2*speedy f 2 x)) := by
  obtain ⟨P,h⟩ := analytic
  let a (j : ℕ) (v : Track) := Tensor.diagonal (P j) v
  let remnant (v : Track) (t : ℝ) := f (t • v) - P.partialSum 3 (t • v)
  have estimate (v : Track) : (fun t : ℝ => remnant v t) =O[cutRay] (fun t => t^3) := by
    have step := (h.isBigO_sub_partialSum_pow 3).comp_tendsto (along v)
    simp only [comp_def,zero_add,norm_smul] at step
    refine step.trans (isBigO_of_le' (c:=‖v‖^3) _ fun t => ?_)
    rw [norm_pow,norm_pow,Real.norm_of_nonneg (by positivity),mul_pow,mul_comm]
  have small (v : Track) : Tendsto (fun t : ℝ => remnant v t/(t:ℂ)^2) cutRay (𝓝 0) := by
    have z := scale_limit (f:=remnant v) 2 0 (by simpa using estimate v)
    simpa only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,div_eq_inv_mul] using z
  have poly (t : ℝ) (v : Track) : P.partialSum 3 (t • v) =
      f 0 + (t:ℂ)*a 1 v + (t:ℂ)^2*a 2 v := by
    change (∑ j ∈ Finset.range 3, Tensor.diagonal (P j) (t • v)) = _
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Tensor.homogeneous,
      pow_zero,pow_one,Complex.real_smul, Complex.ofReal_pow]
    rw [show Tensor.diagonal (P 0) v = f 0 from h.coeff_zero _,one_mul]
  have coeff : speedy f 2 x = a 2 x := by
    unfold speedy Tensor.diagonal Tensor.coeff
    rw [_root_.smul_apply, show iteratedFDeriv ℝ 2 f 0 (fun _ => x) = _ from diag_derivative h 2 x]
    norm_num [a,Tensor.diagonal]
    ring
  have scale (j : ℕ) : a j ((2:ℝ) • x) = (2:ℂ)^j*a j x := by
    simp only [a, Tensor.homogeneous,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  have limit := ((small ((2:ℝ) • x)).sub ((small x).const_mul 2)).add_const (2*a 2 x)
  simp only [mul_zero,sub_zero,zero_add] at limit
  rw [coeff]
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin (α:=ℝ) (a:=0) (s:={0}ᶜ)] with t ht
  have nz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  change remnant _ t/(t:ℂ)^2 - 2*(remnant x t/(t:ℂ)^2) + _ = _
  simp only [remnant,poly,scale,pow_one]
  field_simp [nz]
  ring

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.ray_second_difference
