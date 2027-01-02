import PriceJoined
import PriceMonth
import YM.CF.Mew.Pot

/-! # Dependence of the two initial activities on complex inverse coupling -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.WilsonStartup.Start
open YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Tulip YM.CF.Vale YM.CF.Thera
open scoped Classical Matrix.Norms.L2Operator ComplexConjugate YM.CF.Mew
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side}

theorem priceScalar_ofReal (x : ℝ) :
    priceScalar n x = (x : ℂ) • (1 : Cipher n) := (Complex.coe_smul x (1 : Cipher n)).symm

theorem priceScalar_plus (x y : ℝ) :
    priceScalar n x + Complex.I • priceScalar n y =
      ((x : ℂ) + y * Complex.I) • (1 : Cipher n) := by
  rw [priceScalar_ofReal,priceScalar_ofReal,mul_comm (y : ℂ),smul_smul,add_smul]

theorem priceRail_exp (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (X : Scree.Force n) (V : Pane n) :
    priceRail r D a b X V =
      priceRail r D a 0 X V * Real.exp (-b * charge D a X.val.2 V) := by
  simp only [priceRail,priceLive,neg_zero,zero_mul,Real.exp_zero,one_mul]
  split_ifs <;> ring

theorem pricePhase_complex (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint)
    (X : Scree.Force n) (V : Skye.Orbit n) (b : ℂ) :
    pricePhase (fun t => Real.cos (-b.im * t)) r D a b.re X V +
      Complex.I • pricePhase (fun t => Real.sin (-b.im * t)) r D a b.re X V =
    ((priceRail r D a 0 X V.1 : ℂ) * Complex.exp (-b * (charge D a X.val.2 V.1 : ℂ))) •
      (1 : Cipher n) := by
  simp only [pricePhase,priceScalar_plus,priceRail_exp r D a b.re X V.1]
  refine congrArg (fun z : ℂ => z • (1 : Cipher n)) ?_
  apply Complex.ext <;>
    simp only [Complex.exp_re,Complex.exp_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,mul_one,zero_add,add_zero,sub_zero] <;> ring

theorem pricePhase_entire (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint)
    (X : Scree.Force n) (V : Skye.Orbit n) :
    Differentiable ℂ (fun b : ℂ =>
      pricePhase (fun t => Real.cos (-b.im * t)) r D a b.re X V +
        Complex.I • pricePhase (fun t => Real.sin (-b.im * t)) r D a b.re X V) := by
  simp_rw [pricePhase_complex]
  fun_prop

theorem pricePhase_conjugate (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint)
    (X : Scree.Force n) (V : Skye.Orbit n) (b : ℂ) :
    pricePhase (fun t => Real.cos (-(conj b).im * t)) r D a (conj b).re X V -
      Complex.I • pricePhase (fun t => Real.sin (-(conj b).im * t)) r D a (conj b).re X V =
    pricePhase (fun t => Real.cos (-b.im * t)) r D a b.re X V +
      Complex.I • pricePhase (fun t => Real.sin (-b.im * t)) r D a b.re X V := by
  simp only [pricePhase,Complex.conj_re,Complex.conj_im,neg_neg,neg_mul,Real.cos_neg,
    Real.sin_neg,mul_neg,map_neg,smul_neg,sub_eq_add_neg]

theorem priceInk_affine (f : ℝ → ℝ) (t b : ℝ) (X : Scree.Hub n) (V : Pane n) :
    priceInk f (b*t) X V =
      priceInk f 0 X V + (b : ℂ) • priceInk (fun _ => 0) t X V := by
  have he (x : ℝ) : (b : ℂ) • priceScalar n x = priceScalar n (b*x) := by
    rw [priceScalar_ofReal,priceScalar_ofReal,Complex.ofReal_mul,smul_smul]
  rw [priceInk_scalar,priceInk_scalar,priceInk_scalar,he,← map_add,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply congrArg (priceScalar n)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [priceCorrection,priceFace,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem priceInk_complex (f : ℝ → ℝ) (t : ℝ) (X : Scree.Hub n) (V : Pane n) (z : ℂ) :
    priceInk f (z.re*t) X V + Complex.I • priceInk (fun _ => 0) (z.im*t) X V =
      priceInk f 0 X V + z • priceInk (fun _ => 0) t X V := by
  have h0 : priceInk (fun _ => 0) 0 X V = 0 := by
    simp [priceInk_scalar,priceCorrection,priceFace]
  rw [priceInk_affine f t z.re,priceInk_affine (fun _ => 0) t z.im,h0,zero_add,
    smul_smul,add_assoc,← add_smul,mul_comm Complex.I,Complex.re_add_im]

theorem priceInk_entire (f : ℝ → ℝ) (t : ℝ) (X : Scree.Hub n) (V : Pane n) :
    Differentiable ℂ (fun z : ℂ =>
      priceInk f (z.re*t) X V + Complex.I • priceInk (fun _ => 0) (z.im*t) X V) := by
  simp_rw [priceInk_complex]
  fun_prop

theorem priceInk_conjugate (f : ℝ → ℝ) (t : ℝ) (X : Scree.Hub n) (V : Pane n) (z : ℂ) :
    priceInk f ((conj z).re*t) X V - Complex.I • priceInk (fun _ => 0) ((conj z).im*t) X V =
      priceInk f 0 X V + z • priceInk (fun _ => 0) t X V := by
  have h0 : priceInk (fun _ => 0) 0 X V = 0 := by
    simp [priceInk_scalar,priceCorrection,priceFace]
  rw [Complex.conj_re,Complex.conj_im,priceInk_affine f t z.re,priceInk_affine (fun _ => 0) t (-z.im),
    h0,zero_add,Complex.ofReal_neg,neg_smul,smul_neg,sub_neg_eq_add,
    smul_smul,add_assoc,← add_smul,mul_comm Complex.I,Complex.re_add_im]

/-- Two successive RG weights differ by a factor of at most two in
the direction needed for charging both real samples at the top. -/
theorem price_mesh_ratio (L : Side) {x : ℝ} (hx : 0 < x) (i : ℕ)
    (hi : Real.exp 1 ≤ hat L x i) (ht : billX L ≤ hat L x i) :
    meshSmallness L x i ≤ 2 * meshSmallness L x (i+1) := by
  have h0 := hx.trans_le (crown L x i)
  have h2 := hx.trans_le (crown L x (i+1+1))
  have hab : hat L x i ≤ hat L x (i+1) := by
    unfold hat
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_succ i) (pitch L))
  have hac : hat L x (i+1+1) ≤ 4 * hat L x i := by
    have ha : hat L x (i+1+1) = hat L x i + 2 * billX L := by
      unfold hat
      push_cast
      ring
    linarith only [ha,ht,h0]
  have hs : Real.sqrt (hat L x (i+1+1)) ≤ 2 * Real.sqrt (hat L x i) := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt h0.le]
    exact ⟨by positivity, by norm_num; exact hac⟩
  have hu : (Real.sqrt (hat L x i))⁻¹ ≤ 2 * (Real.sqrt (hat L x (i+1+1)))⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (Real.sqrt_pos.mpr h0) (Real.sqrt_pos.mpr h2),
      one_mul]
    exact hs
  have hp : 1 ≤ Real.log (hat L x i) := (Real.le_log_iff_exp_le h0).mpr hi
  have hv := Real.exp_le_exp.mpr (pow_le_pow_left₀ (Real.log_nonneg hp)
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one hp) (Real.log_le_log h0 hab)) 2)
  change (Real.sqrt (Pressure.betaF SU.group (hat L x i) L))⁻¹ * Pressure.temp (hat L x i) ≤
    2 * ((Real.sqrt (Pressure.betaF SU.group (hat L x (i+1)) L))⁻¹ * Pressure.temp (hat L x (i+1)))
  rw [← hat_succ,← hat_succ,Pressure.temp,Pressure.temp]
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul hu hv (Real.exp_pos _).le (by positivity))
    (show 0 ≤ (Real.sqrt (hat L x (i+1)))⁻¹ by positivity)
  exact hw.trans_eq (by ring)

end
end Paper.Occupied
