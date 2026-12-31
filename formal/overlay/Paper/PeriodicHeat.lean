import Paper.Step02
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons

/-! # The periodic scalar heat kernel

Use the zero momentum once. Bound each other contribution by the
Gaussian integral on the interval to its left. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Comparing each nonzero mode with the interval to its left avoids
an extra constant in the heat bound. -/
theorem gaussian_sum {b : ℝ} (hb : 0 < b) :
    (∑ k : ZMod N.val, if k=0 then 0 else Real.exp (-b * (k.val:ℝ)^2))
      ≤ Real.sqrt (Real.pi/b)/2 := by
  let g := fun x : ℝ => Real.exp (-b * x^2)
  have a : AntitoneOn g (Set.Icc 0 (0+(N.val:ℝ))) := by
    intro x hx y _ e
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.1 e 2)
      (neg_nonpos.mpr hb.le))
  have h := a.sum_le_integral
  rw [intervalIntegral.integral_of_le (by positivity)] at h
  have p : (∫ x in Set.Ioc 0 (0+(N.val:ℝ)), g x) ≤ ∫ x in Set.Ioi 0, g x :=
    setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ hx => hx.1)
  have e := h.trans p
  unfold g at e
  rw [integral_gaussian_Ioi] at e
  simp only [zero_add] at e
  refine le_trans ?_ e
  let T := (Finset.univ : Finset (ZMod N.val)).erase 0
  let f := fun k : ZMod N.val => k.val-1
  have r (k : ZMod N.val) (hk : k ∈ T) : f k + 1 = k.val :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
      ((ZMod.val_eq_zero _).not.mpr (Finset.mem_erase.mp hk).1))
  have t : Set.InjOn f (T : Set (ZMod N.val)) := by
    intro x hx y hy he
    exact ZMod.val_injective _ (by rw [← r x hx,← r y hy,he])
  have d : T.image f ⊆ Finset.range N.val := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt k.val_lt)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg d
    (fun _ _ _ => (Real.exp_pos _).le))
  rw [Finset.sum_image t,← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N.val))]
  simp only [ite_true,zero_add]
  exact le_of_eq (Finset.sum_congr rfl fun k hk => by
    rw [if_neg (Finset.mem_erase.mp hk).1,r k hk])

theorem cosine_bound {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1/2) :
    8*x^2 ≤ 1-Real.cos (2*Real.pi*x) := by
  have w := Real.mul_le_sin (mul_nonneg Real.pi_pos.le p)
    (show Real.pi*x ≤ Real.pi/2 by nlinarith [Real.pi_pos])
  rw [show 2/Real.pi*(Real.pi*x)=2*x by field_simp] at w
  rw [mul_assoc,Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*x)]

theorem cosine_char (k : ZMod N.val) :
    (ZMod.stdAddChar k).re = Real.cos (2*Real.pi*(k.val/(N.val:ℝ))) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply,← Complex.exp_ofReal_mul_I_re]
  push_cast
  ring_nf

theorem circle_heat {u : ℝ} (hu : 0 < u) :
    (∑ k : ZMod N.val, Real.exp (-u*(1-(ZMod.stdAddChar k).re))) ≤
      1 + Real.sqrt (Real.pi/(8*u/(N.val:ℝ)^2)) := by
  have np : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  let b := 8*u/(N.val:ℝ)^2
  have bp : 0 < b := by unfold b; positivity
  let g := fun k : ZMod N.val => if k=0 then (0:ℝ) else Real.exp (-b*k.val^2)
  have gp (k) : 0 ≤ g k := by unfold g; split <;> positivity
  let h := fun k : ZMod N.val => Real.exp (-u*(1-(ZMod.stdAddChar k).re))
  have m (k : ZMod N.val) (kn : k ≠ 0) (e : (k.val:ℝ)/N.val ≤ 1/2) : h k ≤ g k := by
    have t := cosine_bound (by positivity) e
    rw [← cosine_char k] at t
    unfold h g
    rw [if_neg kn,Real.exp_le_exp]
    refine (mul_le_mul_of_nonpos_left t (neg_nonpos.mpr hu.le)).trans ?_
    unfold b
    exact le_of_eq (by ring)
  have y (k) : h k ≤ (if k=0 then 1 else 0)+g k+g (-k) := by
    by_cases kn : k=0
    · subst k; simp [h,g]
    rw [if_neg kn,zero_add]
    by_cases d : (k.val:ℝ)/N.val ≤ 1/2
    · exact (m k kn d).trans (le_add_of_nonneg_right (gp _))
    haveI : NeZero k := ⟨kn⟩
    have a : h k = h (-k) := by simp [h,AddChar.map_neg_eq_conj]
    rw [a]
    refine (m (-k) (neg_ne_zero.mpr kn) ?_).trans (le_add_of_nonneg_left (gp _))
    rw [ZMod.val_neg_of_ne_zero,Nat.cast_sub k.val_lt.le,div_le_iff₀ np]
    linarith [(lt_div_iff₀ np).mp (not_le.mp d)]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun k _ => y k).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
    show (∑ k, g (-k)) = ∑ k, g k from Equiv.sum_comp (Equiv.neg _) g]
  have t : ∑ k, g k ≤ _ := gaussian_sum (N:=N) bp
  unfold b at t
  linarith only [t]

theorem exp_max {w : ℝ} (p : 0 ≤ w) :
    Real.exp (-w) * (1+w)^2 ≤ 4/Real.exp 1 := by
  have a := Real.add_one_le_exp ((w-1)/2)
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ (w-1)/2+1) a 2
  rw [pow_two (Real.exp _),← Real.exp_add,show (w-1)/2+(w-1)/2=w-1 by ring,
    Real.exp_sub] at h
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  nlinarith only [show ((w-1)/2+1)^2 ≤ Real.exp w / Real.exp 1 from h,
    show Real.exp w*(4/Real.exp 1) = 4*(Real.exp w/Real.exp 1) by ring]

theorem heat_constant {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    Real.exp (-(u/t^2)) * ((1+Real.sqrt (Real.pi/(8*u/t^2)))/t)^4 ≤
      9/(Real.exp 1*u^2) := by
  let w := u/t^2
  have p : 0 < w := by unfold w; positivity
  let x := Real.sqrt (Real.pi/(8*w))
  have e : x^2 ≤ 1/(2*w) := by
    rw [show x^2=Real.pi/(8*w) from Real.sq_sqrt (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_lt_four]
  have j : w*(1+x)^2 ≤ 3/2*(1+w) := by
    have z := (le_div_iff₀ (by positivity)).mp e
    nlinarith only [z,mul_nonneg p.le (sq_nonneg (2*x-1))]
  have k := pow_le_pow_left₀ (mul_nonneg p.le (sq_nonneg _)) j 2
  have h := mul_le_mul_of_nonneg_left k (Real.exp_pos (-w)).le
  have a : Real.exp (-w)*(w*(1+x)^2)^2 ≤ 9/Real.exp 1 := by
    refine h.trans ?_
    rw [mul_pow,← mul_assoc,mul_comm (Real.exp _),mul_assoc]
    refine (mul_le_mul_of_nonneg_left (exp_max p.le) (by norm_num : (0:ℝ) ≤ (3/2)^2)).trans ?_
    exact le_of_eq (by ring)
  rw [show 9/(Real.exp 1*u^2)=9/Real.exp 1/u^2 by ring, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) a
  have t1 : 8*u/t^2=8*w := by unfold w; ring
  rw [t1]
  change Real.exp (-w)*((1+x)/t)^4*u^2=_
  unfold w
  ring

/-- The scalar comparison uses periodic momenta, including the zero mode. -/
theorem scalar_heat {u : ℝ} (hu : 0 < u) :
    (∑ k : Lattice N, Real.exp (((∑ i, (ZMod.stdAddChar (k i)).re)
      - (4+1/(N.val:ℝ)^2))*u)) / (N.val:ℝ)^4 ≤ 9/(Real.exp 1*u^2) := by
  have np : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  let f := fun k : ZMod N.val => Real.exp (-u*(1-(ZMod.stdAddChar k).re))
  have kappa (k : Lattice N) :
      Real.exp (((∑ i, (ZMod.stdAddChar (k i)).re) - (4+1/(N.val:ℝ)^2))*u) =
      Real.exp (-(u/(N.val:ℝ)^2)) * ∏ i, f (k i) := by
    unfold f
    rw [← Real.exp_sum,← Real.exp_add,← Finset.mul_sum,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    congr 1
    ring
  simp_rw [kappa]
  rw [← Finset.mul_sum,← Fintype.prod_sum (κ:=fun _ : Fin 4 => ZMod N.val) (fun _ => f),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_div_assoc,← div_pow]
  refine le_trans ?_ (heat_constant hu np)
  have h : 0 ≤ ∑ k, f k := Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg h np.le) (div_le_div_of_nonneg_right (circle_heat hu) np.le) _)
      (Real.exp_pos _).le

/-- The character of the four periodic momenta, with no seam shift. -/
def wave (x k : Lattice N) : ℂ := ∏ i, ZMod.stdAddChar (x i * k i)

theorem wave_add (x y k : Lattice N) :
    wave (x+y) k = wave x k * wave y k := by
  simp only [wave,Pi.add_apply,add_mul,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem wave_neg (x k : Lattice N) :
    wave (-x) k = (starRingEnd ℂ) (wave x k) := by
  simp only [wave,Pi.neg_apply,neg_mul,AddChar.map_neg_eq_conj,map_prod]

theorem wave_unit (k : Lattice N) (i : Fin 4) :
    wave (unitStep i) k = ZMod.stdAddChar (k i) := by
  unfold wave unitStep
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ ji
    simp [Pi.single_eq_of_ne ji]
  simp

theorem wave_zero (k : Lattice N) : wave 0 k = 1 := by simp [wave]

theorem wave_sum (x : Lattice N) :
    (∑ k : Lattice N, wave x k) = if x=0 then (N.val:ℂ)^4 else 0 := by
  split
  next hx =>
    subst x
    simp [wave_zero,Lattice,ZMod.card]
  next hx =>
    unfold wave
    rw [← Fintype.prod_sum (κ:=fun _ : Fin 4 => ZMod N.val)
      (fun i j => ZMod.stdAddChar (x i*j))]
    obtain ⟨i,t⟩ := Function.ne_iff.mp hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ t)

/-- Eigenvalue of the sum of the four symmetrized scalar shifts. -/
def frequency (k : Lattice N) : ℝ := ∑ i, (ZMod.stdAddChar (k i)).re

/-- Periodic walk from zero to x in n steps, with weight one half per step. -/
def walk (n : ℕ) (x : Lattice N) : ℝ :=
  (∑ k, (wave x k).re * frequency k ^ n) / (N.val:ℝ)^4

theorem walk_start (x : Lattice N) : walk 0 x = if x=0 then 1 else 0 := by
  have np : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  simp only [walk,pow_zero,mul_one,← Complex.re_sum,wave_sum]
  split
  · rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re,div_self (by positivity)]
  simp

theorem walk_return (n : ℕ) : walk n (0 : Lattice N) =
    (∑ k : Lattice N, frequency k ^ n) / (N.val:ℝ)^4 := by
  simp [walk,wave_zero]

theorem wave_pair (x k : Lattice N) (i : Fin 4) :
    (wave (x+unitStep i) k).re + (wave (x-unitStep i) k).re =
      2*(wave x k).re*(ZMod.stdAddChar (k i)).re := by
  rw [sub_eq_add_neg,wave_add,wave_add,wave_neg,wave_unit]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem walk_step (n : ℕ) (x : Lattice N) : walk (n+1) x =
    ∑ i, (1/2:ℝ)*(walk n (x+unitStep i)+walk n (x-unitStep i)) := by
  simp only [walk,← add_div,← mul_div_assoc,← Finset.sum_div,← Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [← add_mul,wave_pair]
  rw [pow_succ]
  conv_lhs => rhs; rhs; unfold frequency
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end
end Paper.LowModes
