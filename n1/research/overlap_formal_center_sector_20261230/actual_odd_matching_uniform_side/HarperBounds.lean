import FormConstants

/-! Uniform row estimates for the cyclic scalar magnetic Laplacian.
The punctured comparison is used only in the open interval (0, 2π). -/
set_option autoImplicit false
noncomputable section
open Real
namespace Actual1655.EvenFlux.Harper

def a (h : ℝ) := (1 - cos h) / h
def b (h : ℝ) := sin h / h
def t (h x : ℝ) := b h * sin x
def weight (h x : ℝ) := exp ((cos x - 1) / h)
def cutWeight (h x : ℝ) := weight h x * sin (x/2)

variable {h : ℝ}

theorem trig_a (pos : 0 < h) (small : h ≤ 16/1000) :
    4999/10000*h ≤ a h ∧ a h ≤ 501/1000*h := by
  have d := abs_le.mp (cos_bound (show |h| ≤ 1 by rw [abs_of_pos pos]; linarith))
  rw [abs_of_pos pos] at d
  have q : h^2 ≤ (16/1000:ℝ)^2 := pow_le_pow_left₀ pos.le small 2
  have r := mul_le_mul_of_nonneg_right q (sq_nonneg h)
  rw [a,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> nlinarith [sq_nonneg h]

theorem trig_s (pos : 0 < h) (small : h ≤ 16/1000) :
    999/1000*h ≤ sin h ∧ sin h ≤ h := by
  have d := abs_le.mp (sin_bound (show |h| ≤ 1 by rw [abs_of_pos pos]; linarith))
  rw [abs_of_pos pos] at d
  have q : h^2 ≤ (16/1000:ℝ)^2 := pow_le_pow_left₀ pos.le small 2
  have r : h^4 ≤ (16/1000:ℝ)^4 := pow_le_pow_left₀ pos.le small 4
  have m := mul_le_mul_of_nonneg_right q pos.le
  have n := mul_le_mul_of_nonneg_right r pos.le
  have u := mul_le_mul_of_nonneg_right q (show 0 ≤ h^3 by positivity)
  constructor <;> nlinarith [show 0 ≤ h^3 by positivity]

theorem trig_b (pos : 0 < h) (small : h ≤ 16/1000) :
    999/1000 ≤ b h ∧ b h ≤ 1 := by
  rw [b,le_div_iff₀ pos,div_le_iff₀ pos,one_mul]
  exact trig_s pos small

theorem hyper {y : ℝ} (hy : |y| ≤ 1) :
    cosh y ≤ 1 + y^2/2 + 5/96*y^4 ∧
    (0 ≤ y → y ≤ sinh y) ∧ (y ≤ 0 → sinh y ≤ y) := by
  have p := abs_le.mp (Real.exp_bound hy (show 0 < 4 by decide))
  have m := abs_le.mp (Real.exp_bound (show |-y| ≤ 1 by rwa [abs_neg]) (show 0 < 4 by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_neg,Even.pow_abs (show Even 4 by decide)] at p m
  rw [cosh_eq,sinh_eq]
  refine ⟨by linarith,?_,?_⟩
  · intro yp
    have r := mul_le_mul_of_nonneg_right (le_of_abs_le hy) (pow_nonneg yp 3)
    nlinarith [pow_nonneg yp 3]
  intro yn
  have r := mul_le_mul_of_nonneg_right ((abs_le.mp hy).1) (pow_nonneg (neg_nonneg.mpr yn) 3)
  nlinarith [pow_nonneg (neg_nonneg.mpr yn) 3]

theorem hyper_row (pos : 0 < h) (small : h ≤ 16/1000) (x : ℝ) :
    cosh (t h x) ≤ 1 + (1 - cos x) - 29/100*(1 - cos x)^2 := by
  obtain ⟨bl,bu⟩ := trig_b pos small
  have q : |t h x| ≤ |sin x| := by
    rw [t,abs_mul,abs_of_nonneg (show 0 ≤ b h by linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) bu
  have r := (sq_le_sq.mpr q)
  have y : (t h x)^2 ≤ 2 * (1-cos x) := by
    nlinarith [sin_sq_add_cos_sq x,sq_nonneg (1-cos x)]
  have z := pow_le_pow_left₀ (sq_nonneg (t h x)) y 2
  linarith only [r,z,sin_sq_add_cos_sq x,sq_nonneg (1-cos x),
    (hyper (q.trans (abs_sin_le_one x))).1]

theorem exp_row (pos : 0 < h) (small : h ≤ 16/1000) (x : ℝ) :
    99/100 ≤ exp (-a h * cos x) ∧
    exp (-a h * cos x) ≤ 1 - a h * cos x + 13/100*h^2 := by
  let v := -a h * cos x
  obtain ⟨al,au⟩ := trig_a pos small
  have q : |v| ≤ 501/1000*h := by
    rw [show v = -a h * cos x by rfl,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ a h)]
    exact (mul_le_of_le_one_right (by linarith : 0 ≤ a h) (abs_cos_le_one _)).trans au
  have r : |v| ≤ 1/100 := by linarith
  have e := le_of_abs_le (Real.exp_bound (show |v| ≤ 1 by linarith) (show 0 < 3 by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have m := mul_le_mul_of_nonneg_right r (sq_nonneg |v|)
  have n := pow_le_pow_left₀ (abs_nonneg v) q 2
  rw [sq_abs] at n m
  rw [show 1 - a h * cos x = 1 + v by unfold v; ring]
  change 99/100 ≤ exp v ∧ exp v ≤ 1 + v + 13/100*h^2
  constructor
  · linarith [(abs_le.mp r).1,Real.add_one_le_exp v]
  have cubic : |v|^3 = |v| *v^2 := by rw [← sq_abs v]; ring
  rw [cubic] at e
  linarith [sq_nonneg h]

theorem row_base (pos : 0 < h) (small : h ≤ 16/1000) (x : ℝ) :
    exp (-a h * cos x) * cosh (t h x) ≤
      2 - cos x - 493/1000*h - 27/100*(1-cos x)^2 := by
  obtain ⟨lo,up⟩ := exp_row pos small x
  obtain ⟨al,au⟩ := trig_a pos small
  have c := cos_le_one x
  have d := neg_one_le_cos x
  have s := mul_le_mul_of_nonneg_left (hyper_row pos small x) (Real.exp_pos (-a h * cos x)).le
  have u := mul_le_mul_of_nonneg_right up (show 0 ≤ 1 + (1 - cos x) by linarith)
  have v := mul_le_mul_of_nonneg_right lo (sq_nonneg (1-cos x))
  have m := mul_le_mul_of_nonneg_right (show a h ≤ 9/1000 by linarith) (sq_nonneg (1-cos x))
  have e := mul_le_mul_of_nonneg_right d (sq_nonneg h)
  linarith only [s,u,v,m,e,al,mul_le_mul_of_nonneg_right small pos.le,
    sq_nonneg (1-cos x),pos]

theorem weight_add (pos : 0 < h) (x : ℝ) :
    weight h (x+h) = weight h x * exp (-a h * cos x) * exp (-t h x) ∧
    weight h (x-h) = weight h x * exp (-a h * cos x) * exp (t h x) := by
  simp only [weight,← exp_add,cos_add,cos_sub,a,t,b]
  constructor <;> congr 1 <;> field_simp <;> ring

theorem row_ground (pos : 0 < h) (small : h ≤ 16/1000) (x : ℝ) :
    (weight h (x+h) + weight h (x-h))/2 ≤
      (2 - cos x - 49/100*h) * weight h x := by
  have z := row_base pos small x
  rw [cosh_eq] at z
  rw [(weight_add pos x).1,(weight_add pos x).2]
  have y := mul_le_mul_of_nonneg_right (show
    exp (-a h * cos x) * ((exp (t h x) + exp (-t h x))/2) ≤
      2 - cos x - 49/100*h by linarith [sq_nonneg (1-cos x)])
      (show 0 ≤ weight h x from (Real.exp_pos _).le)
  linarith only [y]

theorem row_gain (pos : 0 < h) (small : h ≤ 16/1000)
    (x : ℝ) (sx : 0 ≤ sin (x/2)) :
    49/100*h * ((1 + cos x) * sin (x/2)) ≤
      exp (-a h * cos x) * sin (h/2) * (cos (x/2) * sinh (t h x)) := by
  obtain ⟨bl,bu⟩ := trig_b pos small
  have bp : 0 ≤ b h := by linarith
  have norm : |t h x| ≤ 1 := by
    rw [t,abs_mul,abs_of_nonneg bp]
    exact (mul_le_of_le_one_left (abs_nonneg _) bu).trans (abs_sin_le_one _)
  obtain ⟨_,yp,yn⟩ := hyper norm
  have cs := Real.cos_two_mul (x/2)
  have ss := Real.sin_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at cs ss
  have g : b h * ((1 + cos x) * sin (x/2)) ≤ cos (x/2) * sinh (t h x) := by
    rw [show b h * ((1 + cos x) * sin (x/2)) = cos (x/2) * t h x by
      rw [t,cs,ss]; ring]
    rcases le_total 0 (cos (x/2)) with c|c
    · apply mul_le_mul_of_nonneg_left (yp _) c
      rw [t,ss]
      exact mul_nonneg bp (mul_nonneg (by positivity) c)
    apply mul_le_mul_of_nonpos_left (yn _) c
    rw [t,ss]
    exact mul_nonpos_of_nonneg_of_nonpos bp (mul_nonpos_of_nonneg_of_nonpos (by positivity) c)
  have s := (trig_s (show 0 < h/2 by positivity) (by linarith)).1
  have ep := (exp_row pos small x).1
  have lower : 49/100*h ≤ exp (-a h * cos x) * sin (h/2) * b h := by
    refine le_trans ?_ (mul_le_mul (mul_le_mul ep s (by positivity) (Real.exp_pos _).le)
      bl (by norm_num) (mul_nonneg (Real.exp_pos _).le (by linarith)))
    linarith
  have positive : 0 ≤ (1 + cos x) * sin (x/2) :=
    mul_nonneg (by linarith [neg_one_le_cos x]) sx
  apply (mul_le_mul_of_nonneg_right lower positive).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left g (mul_nonneg (Real.exp_pos _).le (by linarith))

theorem row_cut (pos : 0 < h) (small : h ≤ 16/1000)
    (x : ℝ) (sx : 0 ≤ sin (x/2)) :
    (cutWeight h (x+h) + cutWeight h (x-h))/2 ≤
      (2 - cos x - 146/100*h) * cutWeight h x := by
  have g := row_gain pos small x sx
  have r := row_base pos small x
  have cp : 0 ≤ cosh (t h x) := by
    rw [cosh_eq]
    positivity
  have k := mul_le_of_le_one_right
    (mul_nonneg (Real.exp_pos (-a h * cos x)).le cp) (cos_le_one (h/2))
  have first := mul_le_mul_of_nonneg_right (k.trans r) sx
  have spare : 2 - cos x - 493/1000*h - 27/100*(1-cos x)^2 -
      49/100*h*(1 + cos x) ≤ 2 - cos x - 146/100*h := by
    nlinarith [sq_nonneg (1 - cos x - h),sq_nonneg (1-cos x),
      mul_le_mul_of_nonneg_right small pos.le]
  have both : exp (-a h * cos x) * cosh (t h x) * cos (h/2) * sin (x/2) -
      exp (-a h * cos x) * sin (h/2) * (cos (x/2) * sinh (t h x)) ≤
      (2 - cos x - 146/100*h) * sin (x/2) := by
    linarith only [g,first,mul_le_mul_of_nonneg_right spare sx]
  rw [cosh_eq,sinh_eq] at both
  have bound := mul_le_mul_of_nonneg_left both (show 0 ≤ weight h x from (Real.exp_pos _).le)
  simp only [cutWeight,add_div,sub_div,sin_add,sin_sub,(weight_add pos x).1,(weight_add pos x).2]
  linarith only [bound]

#print axioms trig_a
#print axioms trig_s
#print axioms trig_b
#print axioms hyper
#print axioms hyper_row
#print axioms exp_row
#print axioms row_base
#print axioms weight_add
#print axioms row_ground
#print axioms row_gain
#print axioms row_cut
end Actual1655.EvenFlux.Harper
