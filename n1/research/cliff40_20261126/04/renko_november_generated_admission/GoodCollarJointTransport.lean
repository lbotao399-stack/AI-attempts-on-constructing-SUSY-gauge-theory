import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace GoodCollarJointTransport

theorem weighted_energy_velocity (beta g M v grad : ℝ)
    (hb : 0<beta) (hg : 0<g) (hM : 0≤M) (_hv : 0≤v)
    (h : grad^2+(beta*g/2)*v^2 ≤ v*(beta*M)) :
    v ≤ 2*M/g := by
  by_contra! bad
  have hden : 0<g := hg
  have hprod : 2*M < v*g := (div_lt_iff₀ hden).mp bad
  have hv' : 0<v := lt_of_le_of_lt (by positivity : 0≤2*M/g) bad
  have hpos := mul_pos hb hv'
  have hh := mul_pos (sub_pos.mpr hprod) hpos
  nlinarith only [hh,h,sq_nonneg grad]

theorem weighted_energy_gradient (beta g M v grad : ℝ)
    (hb : 0<beta) (hg : 0<g) (hM : 0≤M) (hv : 0≤v)
    (h : grad^2+(beta*g/2)*v^2 ≤ v*(beta*M)) :
    grad ≤ M*Real.sqrt (2*beta/g) := by
  have hV := weighted_energy_velocity beta g M v grad hb hg hM hv h
  have hA := mul_le_mul_of_nonneg_right hV (show 0≤beta*M by positivity)
  have hB : 0≤(beta*g/2)*v^2 := by positivity
  have hsq : grad^2 ≤ (M*Real.sqrt (2*beta/g))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hid : 2*M/g*(beta*M)=M^2*(2*beta/g) := by ring
    rw [hid] at hA
    linarith only [h,hA,hB]
  by_contra! bad
  have hn : 0≤M*Real.sqrt (2*beta/g) := by positivity
  have hcontra := pow_lt_pow_left₀ bad hn (by decide : (2:ℕ)≠0)
  linarith

theorem finite_weighted_flux {ι : Type*} (S : Finset ι) (r b c : ι→ℝ)
    (N B C K : ℝ) (hN : 0≤N) (hB : 0≤B) (hC : 0≤C) (hK : 0≤K)
    (hr : (∑ i ∈ S, (r i)^2) ≤ N)
    (hb : (∑ i ∈ S, (b i)^2) ≤ B^2)
    (hc : (∑ i ∈ S, (c i)^2) ≤ C^2) :
    (∑ i ∈ S, r i*b i)+K*(∑ i ∈ S, r i*c i) ≤ Real.sqrt N*(B+K*C) := by
  have cs (f : ι→ℝ) (D : ℝ) (hD : 0≤D)
      (hf : (∑ i ∈ S, (f i)^2) ≤ D^2) :
      (∑ i ∈ S, r i*f i) ≤ Real.sqrt N*D := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq S r f
    have hnn : 0≤(∑ i ∈ S, (f i)^2) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hmul := mul_le_mul hr hf hnn hN
    have hsq : (∑ i ∈ S, r i*f i)^2 ≤ (Real.sqrt N*D)^2 := by
      rw [mul_pow,Real.sq_sqrt hN]
      exact hh.trans hmul
    by_contra! bad
    have h0 : 0≤Real.sqrt N*D := by positivity
    have hh' := pow_lt_pow_left₀ bad h0 (by decide : (2:ℕ)≠0)
    linarith
  have h1 := cs b B hB hb
  have h2 := mul_le_mul_of_nonneg_left (cs c C hC hc) hK
  nlinarith only [h1,h2]

theorem hamming_invoice (beta g M0 M1 v grad R ell ng cost : ℝ)
    (hb : 0<beta) (hg : 0<g) (h0 : 0≤M0) (h1 : 0≤M1) (hv : 0≤v)
    (hR : 0≤R) (hl : 0≤ell) (hn : 0≤ng)
    (he : grad^2+(beta*g/2)*v^2 ≤ v*(beta*M1))
    (hc : cost ≤ ng*ell*R*(grad+beta*M0*v)) :
    cost ≤ ng*ell*R*M1*(Real.sqrt (2*beta/g)+(2*M0/g)*beta) := by
  have hv' := weighted_energy_velocity beta g M1 v grad hb hg h1 hv he
  have hg' := weighted_energy_gradient beta g M1 v grad hb hg h1 hv he
  have hw := mul_le_mul_of_nonneg_left hv' (show 0≤beta*M0 by positivity)
  have hsum := add_le_add hg' hw
  have ht := mul_le_mul_of_nonneg_left hsum (show 0≤ng*ell*R by positivity)
  calc
    _ ≤ _ := hc
    _ ≤ _ := ht
    _ = _ := by ring

theorem alarm_energy_reset (A B theta X held shell mass E tqi beta gain : ℝ)
    (hA : 0<A) (hB : 0<B) (_hb : 0<beta) (_hth : 0≤theta)
    (hθ : 2*A*B*theta=1)
    (hheld : held ≤ theta*X/2) (hshell : shell ≤ theta*X)
    (hE : mass ≤ X) (ht : tqi ≤ X)
    (hgain : X/A-B*(shell+held+E/beta) ≤ gain) :
    (mass+tqi)/(8*A)-B*E/beta ≤ gain := by
  have hsh : shell+held ≤ (3/2)*theta*X := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsh hB.le
  have hid : B*((3/2)*theta*X)=3*X/(4*A) := by
    calc
      B*((3/2)*theta*X) = (3*X/(4*A))*(2*A*B*theta) := by field_simp; ring
      _ = _ := by rw [hθ,mul_one]
  rw [hid] at hmul
  have hfirst : X/(4*A)-B*E/beta ≤ gain := by
    have hident : X/A-3*X/(4*A)=X/(4*A) := by ring
    have hsplit : B*(shell+held+E/beta)=B*(shell+held)+B*E/beta := by ring
    rw [hsplit] at hgain
    linarith only [hmul,hgain,hident]
  have hnext : mass+tqi ≤ 2*X := by linarith
  have hdiv := div_le_div_of_nonneg_right hnext (show 0≤8*A by positivity)
  have hident : 2*X/(8*A)=X/(4*A) := by ring
  linarith only [hfirst,hdiv,hident]

theorem alarm_owner_payment (A qpow K0 K1 a B c h i : ℝ)
    (hA : 0<A) (hqp : 0<qpow) (ha : 0≤a)
    (h0 : 8*A*(c+h+i+1) ≤ K0*qpow)
    (h1 : 8*A*h ≤ K1*qpow)
    (hB : K0+K1*a ≤ B) :
    (1+a)*h+i+1 ≤ B*qpow/(8*A)-c := by
  have hmul := mul_le_mul_of_nonneg_right h1 ha
  have hmb := mul_le_mul_of_nonneg_right hB hqp.le
  have hsum : 8*A*((1+a)*h+i+1+c) ≤ B*qpow := by
    nlinarith only [h0,hmul,hmb]
  have hd := (le_div_iff₀ (show 0<8*A by positivity)).mpr (by
    simpa [mul_comm] using hsum)
  simpa only [mul_comm] using (show h*(1+a)+i+1 ≤ qpow*B/(8*A)-c by linarith only [hd])

theorem shell_growth_lower (l q : ℝ) (hl : 0≤l) (hq : 0≤q) :
    8*q*l^3 ≤ (l+2*q)^4-l^4 := by
  have h1 : 0≤24*l^2*q^2 := by positivity
  have h2 : 0≤32*l*q^3 := by positivity
  have h3 : 0≤16*q^4 := by positivity
  nlinarith only [h1,h2,h3]

theorem far_exponent_necessary (l q omega t : ℝ) (hl : 1≤l) (_ht : 0<t)
    (h : l^4*Real.exp (4*omega*(l-1)-t*q/2) ≤ 1) :
    8*omega*(l-1) ≤ t*q := by
  have hp : (1:ℝ) ≤ l^4 := by
    simpa using pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hl 4
  have expnonneg := (Real.exp_pos (4*omega*(l-1)-t*q/2)).le
  have hm := mul_le_mul_of_nonneg_right hp expnonneg
  have hexp : Real.exp (4*omega*(l-1)-t*q/2) ≤ 1 := by
    linarith only [hm,h]
  have hexp' : Real.exp (4*omega*(l-1)-t*q/2) ≤ Real.exp 0 := by simpa only [Real.exp_zero] using hexp
  have he := Real.exp_le_exp.mp hexp'
  linarith

theorem scale_conflict (l q omega t beta C : ℝ)
    (hl : 2≤l) (ht : 0<t) (hw : 0<omega) (hb : 0≤beta)
    (hfar : l^4*Real.exp (4*omega*(l-1)-t*q/2) ≤ 1)
    (hnear : beta*q/l ≤ C) :
    4*omega*beta ≤ C*t := by
  have hf := far_exponent_necessary l q omega t (by linarith) ht hfar
  have hx := mul_nonneg (show 0≤l-2 by linarith) hw.le
  have h1 : 4*omega*l ≤ t*q := by nlinarith only [hf,hx]
  have h2 := mul_le_mul_of_nonneg_right h1 hb
  have hnear' := (div_le_iff₀ (show 0<l by linarith)).mp hnear
  have h3 := mul_le_mul_of_nonneg_right hnear' ht.le
  have h4 : (4*omega*beta-C*t)*l ≤ 0 := by nlinarith only [h2,h3]
  by_contra! bad
  have h5 := mul_pos (sub_pos.mpr bad) (show 0<l by linarith)
  linarith

#print axioms weighted_energy_velocity
#print axioms weighted_energy_gradient
#print axioms finite_weighted_flux
#print axioms hamming_invoice
#print axioms alarm_energy_reset
#print axioms alarm_owner_payment
#print axioms shell_growth_lower
#print axioms far_exponent_necessary
#print axioms scale_conflict
end GoodCollarJointTransport
