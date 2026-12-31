import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace NativeFarComplement

theorem tilt_chord (a b m y : ℝ) (hab : a < b) (ham : a ≤ m) (hmb : m ≤ b)
    (hay : a ≤ y) (hyb : y ≤ b) :
    |y-m| ≤ ((b-y)*(m-a)+(y-a)*(b-m))/(b-a) := by
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  rcases le_total y m with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hay) (sub_nonneg.mpr hmb)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hyb) (sub_nonneg.mpr ham)]

theorem tilt_sharp (a b m sa sb : ℝ) (ha : 0 < sa) (hab : sa < sb)
    (ha2 : a=sa^2) (hb2 : b=sb^2) (hm : 0 < m) :
    (b-m)*(m-a)/((b-a)*m) ≤ (sb-sa)/(sb+sa) := by
  have hb : 0 < sb := ha.trans hab
  have hba : 0 < b-a := by
    rw [ha2,hb2]
    nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < sb+sa by linarith)]
  have hden : 0 < (b-a)*m := mul_pos hba hm
  have hden' : 0 < sb+sa := by positivity
  apply (div_le_div_iff₀ hden hden').mpr
  rw [ha2,hb2]
  have hf : (sb-sa)*((sb^2-sa^2)*m)-(sb^2-m)*(m-sa^2)*(sb+sa)
      = (sb+sa)*(m-sa*sb)^2 := by ring
  have hh := mul_nonneg hden'.le (sq_nonneg (m-sa*sb))
  linarith only [hf, hh]

theorem mixed_response (B A beta g e direct cov response : ℝ)
    (hb : 0 < beta) (hg : 0 < g)
    (hd : |direct| ≤ beta*B*e)
    (hc : |cov| ≤ (2/(beta*g))*(beta*A)*(beta*A*e))
    (he : response=direct-cov) :
    |response| ≤ beta*e*(B+2*A^2/g) := by
  rw [he]
  calc
    |direct-cov| ≤ |direct|+|cov| := by simpa [sub_eq_add_neg] using abs_add_le direct (-cov)
    _ ≤ beta*B*e+(2/(beta*g))*(beta*A)*(beta*A*e) := add_le_add hd hc
    _ = beta*e*(B+2*A^2/g) := by field_simp

theorem oscillation_tv (h D beta w integral osc : ℝ)
    (h1 : integral ≤ osc) (h2 : osc ≤ 2*h*D*beta*w) :
    integral/2 ≤ h*D*beta*w := by linarith

theorem path_count_bound (Delta p count event : ℝ) (k : ℕ)
    (_hD : 0 ≤ Delta) (hp : 0 ≤ p) (hc : count ≤ Delta^k)
    (he : event ≤ count*p^(k+1)) :
    event ≤ p*(Delta*p)^k := by
  calc
    event ≤ count*p^(k+1) := he
    _ ≤ Delta^k*p^(k+1) := mul_le_mul_of_nonneg_right hc (pow_nonneg hp _)
    _ = p*(Delta*p)^k := by rw [pow_succ p,mul_pow]; ring

theorem cluster_count_bound (Delta p count event : ℝ) (k : ℕ)
    (hD : 0 ≤ Delta) (hp : 0 ≤ p) (hc : count ≤ (4*Delta)^k)
    (he : event ≤ count*p^(k+1)) :
    event ≤ p*(4*Delta*p)^k := by
  exact path_count_bound (4*Delta) p count event k (by positivity) hp hc he

theorem holder_event_scalar (x a b p : ℝ)
    (_hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (h : x^4 ≤ a^4*b^4*p^2) :
    x ≤ a*b*Real.sqrt p := by
  have hroot := Real.sqrt_nonneg p
  have hsq := Real.sq_sqrt hp
  have he : (a*b*Real.sqrt p)^4 = a^4*b^4*p^2 := by
    calc
      (a*b*Real.sqrt p)^4 = a^4*b^4*((Real.sqrt p)^2)^2 := by ring
      _ = _ := by rw [hsq]
  have hh : 0 ≤ a*b*Real.sqrt p := by positivity
  by_contra! bad
  have hr := pow_lt_pow_left₀ bad hh (by decide : (4:ℕ) ≠ 0)
  linarith only [h,he,hr]

theorem coupling_step (N v delta costs removed added result : ℝ)
    (hN : 0 < N) (_hv : 0 ≤ v) (_hd : 0 ≤ delta)
    (hc : costs ≤ (1-delta)*v) (hr : v ≤ removed) (ha : added ≤ costs)
    (hres : result ≤ 1+(added-removed)/N) :
    result ≤ 1-delta*v/N := by
  have h : added-removed ≤ -delta*v := by linarith
  have hh := div_le_div_of_nonneg_right h hN.le
  rw [neg_mul, neg_div] at hh
  linarith

theorem weighted_triangle (wi wj e cost : ℝ)
    (hw : wi ≤ wj*e) (hc : 0 ≤ cost) :
    wi*cost ≤ wj*(e*cost) := by
  calc
    wi*cost ≤ (wj*e)*cost := mul_le_mul_of_nonneg_right hw hc
    _ = _ := by ring

theorem shell_identity (l : ℝ) :
    ((l+2)^4-l^4)*(l^4-(l-2)^4)=64*(l^2-1)*(l^4+4) := by ring

theorem shell_bound_fails (l : ℝ) (hl : 3 ≤ l) :
    l^4 < ((l+2)^4-l^4)*(l^4-(l-2)^4) := by
  rw [shell_identity]
  have hsq : 1 ≤ l^2-1 := by nlinarith only [mul_nonneg (show 0 ≤ l-3 by linarith) (show 0 ≤ l+3 by linarith)]
  have hpos : 0 < l^4+4 := by positivity
  have hm := mul_le_mul_of_nonneg_right hsq hpos.le
  nlinarith only [hm, hpos, pow_nonneg (show 0 ≤ l by linarith) 4]

noncomputable def heat (p : ℝ × ℝ) : ℝ × ℝ := ((p.1+p.2)/2,(p.1+p.2)/2)

theorem heat_idempotent (p : ℝ × ℝ) : heat (heat p)=heat p := by
  apply Prod.ext <;> unfold heat <;> ring

theorem heat_reversible (p q : ℝ × ℝ) :
    (heat p).1*q.1+(heat p).2*q.2 = p.1*(heat q).1+p.2*(heat q).2 := by
  unfold heat
  ring

theorem heat_not_injective : ¬ Function.Injective heat := by
  intro h
  have he : heat ((0:ℝ),1)=heat ((1:ℝ),0) := by norm_num [heat]
  have hh := congrArg Prod.fst (h he)
  norm_num at hh

/-- Finite-event Holder, with no probability normalization assumed beyond nonnegative weights. -/
theorem finite_holder_event {ι : Type*} (S : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (A B P : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (ha : (∑ i ∈ S, w i*(a i)^4) ≤ A^4)
    (hb : (∑ i ∈ S, w i*(b i)^4) ≤ B^4)
    (hp : (∑ i ∈ S, w i) ≤ P) :
    (∑ i ∈ S, w i*|a i*b i|) ≤ A*B*Real.sqrt P := by
  let X := ∑ i ∈ S, w i*|a i*b i|
  let Y := ∑ i ∈ S, w i*(a i)^2*(b i)^2
  let p := ∑ i ∈ S, w i
  let AA := ∑ i ∈ S, w i*(a i)^4
  let BB := ∑ i ∈ S, w i*(b i)^4
  have hX : 0 ≤ X := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (abs_nonneg _))
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun i hi => mul_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (sq_nonneg _))
  have hp0 : 0 ≤ p := Finset.sum_nonneg hw
  have hAA : 0 ≤ AA := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (by positivity))
  have hBB : 0 ≤ BB := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (by positivity))
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i)*|a i*b i|) (fun i => Real.sqrt (w i))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i)*(a i)^2) (fun i => Real.sqrt (w i)*(b i)^2)
  have e1 : (∑ i ∈ S, Real.sqrt (w i)*|a i*b i| * Real.sqrt (w i))=X := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show Real.sqrt (w i)*|a i*b i| * Real.sqrt (w i)=(Real.sqrt (w i))^2*|a i*b i| by ring, Real.sq_sqrt (hw i hi)]
  have e2 : (∑ i ∈ S, (Real.sqrt (w i)*|a i*b i|)^2)=Y := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs, mul_pow]
    ring
  have e3 : (∑ i ∈ S, (Real.sqrt (w i))^2)=p := by
    exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi))
  have e4 : (∑ i ∈ S, Real.sqrt (w i)*(a i)^2*(Real.sqrt (w i)*(b i)^2))=Y := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show Real.sqrt (w i)*(a i)^2*(Real.sqrt (w i)*(b i)^2)=(Real.sqrt (w i))^2*(a i)^2*(b i)^2 by ring,
      Real.sq_sqrt (hw i hi)]
  have e5 : (∑ i ∈ S, (Real.sqrt (w i)*(a i)^2)^2)=AA := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
    ring
  have e6 : (∑ i ∈ S, (Real.sqrt (w i)*(b i)^2)^2)=BB := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
    ring
  rw [e1,e2,e3] at h1
  rw [e4,e5,e6] at h2
  have hs1 := mul_self_le_mul_self (sq_nonneg X) h1
  have hs2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg p)
  have hAB : AA*BB ≤ A^4*B^4 := mul_le_mul ha hb hBB (by positivity)
  have hpp : p^2 ≤ P^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p+P by linarith)]
  have hABP := mul_le_mul hAB hpp (sq_nonneg p) (show 0 ≤ A^4*B^4 by positivity)
  apply holder_event_scalar X A B P hX hA hB hP
  nlinarith only [hs1,hs2,hABP]

theorem path_exp_bound (q p rate dist step : ℝ) (k : ℕ)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hr : 0 ≤ rate) (_hs : 0 < step)
    (hcost : q ≤ Real.exp (-rate*step))
    (hd : dist ≤ step*(k:ℝ)) :
    p*q^k ≤ p*Real.exp (-rate*dist) := by
  apply mul_le_mul_of_nonneg_left _ hp
  calc
    q^k ≤ (Real.exp (-rate*step))^k := pow_le_pow_left₀ hq hcost _
    _ = Real.exp ((k:ℝ)*(-rate*step)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-rate*dist) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hd hr]

theorem finite_tilt_tv {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (a b m sa sb : ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (h1 : (∑ i ∈ S,w i)=1) (hmean : (∑ i ∈ S,w i*y i)=m)
    (hm : 0 < m) (ham : a ≤ m) (hmb : m ≤ b) (hab : a < b)
    (hy : ∀ i ∈ S,a ≤ y i ∧ y i ≤ b)
    (hsa : 0 < sa) (hsab : sa < sb) (ha2 : a=sa^2) (hb2 : b=sb^2) :
    (∑ i ∈ S,w i*|y i-m|)/(2*m) ≤ (sb-sa)/(sb+sa) := by
  have hden : 0 < b-a := sub_pos.mpr hab
  have hden' : 0 < 2*m := by positivity
  have hsum : (∑ i ∈ S,w i*|y i-m|) ≤
      ∑ i ∈ S,w i*(((b-y i)*(m-a)+(y i-a)*(b-m))/(b-a)) := by
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (tilt_chord a b m (y i) hab ham hmb (hy i hi).1 (hy i hi).2) (hw i hi))
  have hrew : (∑ i ∈ S,w i*(((b-y i)*(m-a)+(y i-a)*(b-m))/(b-a))) =
      2*(b-m)*(m-a)/(b-a) := by
    calc
      _ = ∑ i ∈ S,((b*(m-a)-a*(b-m))/(b-a)*w i +
            ((b-m)-(m-a))/(b-a)*(w i*y i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        field_simp
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,h1,hmean]
        field_simp
        ring
  rw [hrew] at hsum
  calc
    _ ≤ (2*(b-m)*(m-a)/(b-a))/(2*m) := div_le_div_of_nonneg_right hsum hden'.le
    _ = (b-m)*(m-a)/((b-a)*m) := by field_simp
    _ ≤ _ := tilt_sharp a b m sa sb hsa hsab ha2 hb2 hm

#print axioms path_exp_bound
#print axioms finite_tilt_tv
#print axioms finite_holder_event
#print axioms tilt_chord
#print axioms tilt_sharp
#print axioms mixed_response
#print axioms oscillation_tv
#print axioms path_count_bound
#print axioms cluster_count_bound
#print axioms holder_event_scalar
#print axioms coupling_step
#print axioms weighted_triangle
#print axioms shell_identity
#print axioms shell_bound_fails
#print axioms heat_idempotent
#print axioms heat_reversible
#print axioms heat_not_injective
end NativeFarComplement
