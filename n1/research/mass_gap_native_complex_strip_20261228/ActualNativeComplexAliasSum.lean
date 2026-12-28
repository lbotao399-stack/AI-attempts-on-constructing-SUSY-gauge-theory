import XuGap.ActualNativeComplexCone
import XuGap.NativeSmoothBandAliasSum947
namespace XuGap.ActualNativeComplexAliasSum
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeComplexCone
open XuGap.ActualNativeComplexWilson XuGap.ActualNativeWilsonScaledDenominator
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAliasSum947

def complexAliasArg (M:ℕ) (p:Fin 4→ℂ) (r:Alias) : Fin 4→ℂ :=
  fun i=>(p i+2*(Real.pi:ℂ)*(r i:ℂ))/(M:ℂ)

theorem complexAliasArg_re (M:ℕ) (hM:0<M) (p:Fin 4→ℂ) (r:Alias) (i:Fin 4):
    (complexAliasArg M p r i).re=aliasArg M (fun j=>(p j).re) r i:=by
  unfold complexAliasArg aliasArg
  have hm : 0<(M:ℝ):=by exact_mod_cast hM
  rw [Complex.div_re]
  simp
  field_simp [hm.ne']
  ring

theorem complexAliasArg_im (M:ℕ) (hM:0<M) (p:Fin 4→ℂ) (r:Alias) (i:Fin 4):
    (complexAliasArg M p r i).im=(p i).im/(M:ℝ):=by
  unfold complexAliasArg
  have hm : 0<(M:ℝ):=by exact_mod_cast hM
  rw [Complex.div_im]
  simp
  field_simp [hm.ne']
  ring

def boxB : ℝ:=2*Real.exp (1/2)

theorem boxB_pos : 0<boxB :=by unfold boxB; positivity

/-- Actual entire centered box on every literal alias, including the
principal removable zero. -/
theorem alias_entire_box_bound (k:ℕ) (p:Fin 4→ℂ) (r:Alias) (i:Fin 4)
    (hp:∀ j,|(p j).re|≤Real.pi)
    (hi:∀ j,|(p j).im|≤1)
    (hq:∀ j,|aliasArg (2*k+1) (fun l=>(p l).re) r j|≤Real.pi):
    ‖complexDirichletBox k (complexAliasArg (2*k+1) p r i)‖≤boxB/(1+|(r i:ℝ)|) :=by
  let M:=2*k+1
  have hM:0<M:=by omega
  have hm:0<(M:ℝ):=by exact_mod_cast hM
  by_cases hr:r i=0
  · have hb:=complexDirichletBox_strip k (complexAliasArg M p r i)
    rw [complexAliasArg_im M hM,abs_div,abs_of_pos hm] at hb
    have h1:(k:ℝ)*(|(p i).im|/(M:ℝ))≤1/2 := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hm).mpr
      dsimp [M]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (hi i) (Nat.cast_nonneg k)]
    have he:=Real.exp_le_exp.mpr h1
    have h2:=hb.trans he
    change ‖complexDirichletBox k (complexAliasArg M p r i)‖≤_
    rw [hr,Int.cast_zero,abs_zero,add_zero,div_one]
    unfold boxB
    linarith [Real.exp_pos (1/2)]
  · have hden:=alias_sine_denominator M hM (p i) (r i) (hp i) hr (hq i)
    have hd : Complex.sin (complexAliasArg M p r i/2)≠0:=by
      intro h
      change |(r i:ℝ)|≤ ‖(M:ℂ)*Complex.sin (complexAliasArg M p r i/2)‖ at hden
      rw [h,mul_zero,norm_zero] at hden
      exact (abs_pos.mpr (by exact_mod_cast hr)).not_le hden
    rw [complexDirichletBox_eq_quotient k _ hd]
    change ‖Complex.sin ((M:ℂ)*complexAliasArg M p r i/2) /
        ((M:ℂ)*Complex.sin (complexAliasArg M p r i/2))‖≤_
    have he:(M:ℂ)*complexAliasArg M p r i/2=(p i+2*(Real.pi:ℂ)*(r i:ℂ))/2:=by
      unfold complexAliasArg
      have hmC:(M:ℂ)≠0:=by exact_mod_cast hm.ne'
      field_simp [hmC]
    rw [he]
    exact (alias_complex_box_bound M hM (p i) (r i) (hp i) hr (hq i)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hi i])) (by norm_num)) (by positivity))

def complexBox (k:ℕ) (q:Fin 4→ℂ) : ℂ :=∏ i:Fin 4,complexDirichletBox k (q i)

theorem alias_complexBox_weight8 (k:ℕ) (p:Fin 4→ℂ) (r:Alias)
    (hp:∀ j,|(p j).re|≤Real.pi)
    (hi:∀ j,|(p j).im|≤1)
    (hq:∀ j,|aliasArg (2*k+1) (fun l=>(p l).re) r j|≤Real.pi):
    ‖complexBox k (complexAliasArg (2*k+1) p r)‖^8≤boxB^32*aliasWeight r :=by
  unfold complexBox aliasWeight
  rw [norm_prod,←Finset.prod_pow]
  have hpt (i:Fin 4):‖complexDirichletBox k (complexAliasArg (2*k+1) p r i)‖^8 ≤ boxB^8*axisWeight (r i) :=by
    have h:=alias_entire_box_bound k p r i hp hi hq
    have hb : ‖complexDirichletBox k (complexAliasArg (2*k+1) p r i)‖≤boxB :=
      h.trans (div_le_self boxB_pos.le (by linarith [abs_nonneg (r i:ℝ)]))
    have h2:=pow_le_pow_left₀ (norm_nonneg _) h 2
    have h6:=pow_le_pow_left₀ (norm_nonneg _) hb 6
    calc
      _ = ‖complexDirichletBox k (complexAliasArg (2*k+1) p r i)‖^2 *
          ‖complexDirichletBox k (complexAliasArg (2*k+1) p r i)‖^6:=by ring
      _≤(boxB/(1+|(r i:ℝ)|))^2*boxB^6:=mul_le_mul h2 h6 (by positivity) (by have hb:=boxB_pos; positivity)
      _=_:=by unfold axisWeight; field_simp; ring
  calc
    _≤∏ i:Fin 4,boxB^8*axisWeight (r i):=Finset.prod_le_prod (fun _ _=>by positivity) (fun i _=>hpt i)
    _=_:=by rw [Finset.prod_mul_distrib]; simp [←pow_mul]

/-- Actual finite nonprincipal alias envelope. Each individual component
is bounded independently of M before the absolutely summable box sum. -/
theorem complex_nonprincipal_spin_bound (M:ℕ) (hM:0<M) (p:Fin 4→ℂ) (r:Alias) (hr:r≠0)
    (theta:ℝ) (ht:0≤theta) (hθ:(M:ℝ)*theta≤2)
    (hp:∀ j,|(p j).re|≤Real.pi)
    (hi:∀ j,|(p j).im|≤Real.pi*coneWidth)
    (hq:∀ j,|aliasArg M (fun l=>(p l).re) r j|≤Real.pi) (i:Fin 4):
    ‖(theta:ℂ)*Complex.sin (complexAliasArg M p r i)/denom (complexAliasArg M p r)‖ ≤
      4*Real.exp 1*Real.pi :=by
  let q:=complexAliasArg M p r
  let R := ‖fun j:Fin 4=>(q j).re‖
  have hm:0<(M:ℝ):=by exact_mod_cast hM
  have hh:Real.pi/(M:ℝ)≤R:=by
    have h:=aliasArg_norm_nonprincipal M hM (fun l=>(p l).re) hp r hr
    have he : (fun j:Fin 4=>(q j).re)=aliasArg M (fun l=>(p l).re) r:=funext (complexAliasArg_re M hM p r)
    change Real.pi/(M:ℝ)≤‖fun j:Fin 4=>(q j).re‖
    rw [he]
    exact h
  have hR : 0<R :=(div_pos Real.pi_pos hm).trans_le hh
  have hreal:∀ j,|(q j).re|≤Real.pi:=fun j=>by simpa [q,complexAliasArg_re M hM] using hq j
  have hc:∀ j,|(q j).im|≤coneWidth*R:=by
    intro j
    rw [show (q j).im=(p j).im/(M:ℝ) from complexAliasArg_im M hM p r j,abs_div,abs_of_pos hm]
    calc
      _≤Real.pi*coneWidth/(M:ℝ):=div_le_div_of_nonneg_right (hi j) hm.le
      _≤_:=by rw [mul_comm Real.pi, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hh coneWidth_pos.le
  have hden:=denom_real_cone q hreal hR hc
  have hRe:|(q i).re|≤R:=by
    simpa [Real.norm_eq_abs] using ((pi_norm_le_iff_of_nonneg (norm_nonneg (fun j:Fin 4=>(q j).re))).mp le_rfl i)
  have hc1:coneWidth≤1/4:=(min_le_left _ _).trans (min_le_left _ _)
  have hRπ:R≤Real.pi:=(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun j=>by simpa [Real.norm_eq_abs] using hreal j)
  have hqimag:|(q i).im|≤1:=by
    have hcσ:coneWidth≤uniformWidth/(4*Real.pi):=(min_le_left _ _).trans (min_le_right _ _)
    have h:=mul_le_mul hcσ hRπ hR.le (div_nonneg uniformWidth_positive.le (by positivity))
    have he:uniformWidth/(4*Real.pi)*Real.pi=uniformWidth/4:=by field_simp [Real.pi_ne_zero]; ring
    rw [he] at h
    linarith [hc i,uniformWidth_le_half]
  have hnorm:‖q i‖≤2*R:=by
    have he := norm_add_le ((q i).re:ℂ) (((q i).im:ℂ)*Complex.I)
    rw [Complex.re_add_im,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at he
    linarith [hRe,hc i,mul_le_mul_of_nonneg_right hc1 hR.le]
  have hn : ‖Complex.sin (q i)‖≤2*Real.exp 1*R:=
    (sin_order_one _ hqimag).trans (by nlinarith [mul_le_mul_of_nonneg_left hnorm (Real.exp_pos 1).le])
  change ‖(theta:ℂ)*Complex.sin (q i)/denom q‖≤_
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have hd0:0<(R/Real.pi)^2:=by positivity
  have hθR : theta≤2/(M:ℝ):=(le_div_iff₀ hm).mpr (by simpa [mul_comm] using hθ)
  calc
    _≤((2/(M:ℝ))*(2*Real.exp 1*R))/((R/Real.pi)^2):=
      (div_le_div_of_nonneg_right (mul_le_mul hθR hn (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hd0 hden)
    _=4*Real.exp 1*Real.pi*(Real.pi/((M:ℝ)*R)):=by
      field_simp [hm.ne',hR.ne',Real.pi_ne_zero]; ring
    _≤_:=by
      have hmR : 0<(M:ℝ)*R :=mul_pos hm hR
      have hh' := (div_le_iff₀ hm).mp hh
      have hf:Real.pi/((M:ℝ)*R)≤1:=(div_le_one hmR).mpr (by simpa [mul_comm] using hh')
      exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (mul_one _)

/-- Summable actual finite smooth (four box) nonprincipal vector
component, independent of M and of cardinality of its alias set. -/
theorem complex_nonprincipal_sum_bound (k:ℕ) (p:Fin 4→ℂ) (A:Finset Alias)
    (theta:ℝ) (ht:0≤theta) (hθ:((2*k+1:ℕ):ℝ)*theta≤2)
    (hp:∀ j,|(p j).re|≤Real.pi) (hi:∀ j,|(p j).im|≤Real.pi*coneWidth)
    (hA:∀ r∈A,r≠0 ∧ ∀ j,|aliasArg (2*k+1) (fun l=>(p l).re) r j|≤Real.pi)
    (i:Fin 4) :
    ‖∑ r∈A,complexBox k (complexAliasArg (2*k+1) p r)^8*
      ((theta:ℂ)*Complex.sin (complexAliasArg (2*k+1) p r i)/denom (complexAliasArg (2*k+1) p r))‖
      ≤boxB^32*(4*Real.exp 1*Real.pi)*axisSum^4:=by
  have hp1(j:Fin 4):|(p j).im|≤1:=by
    have hc:coneWidth≤uniformWidth/(4*Real.pi):=(min_le_left _ _).trans (min_le_right _ _)
    have h:=mul_le_mul_of_nonneg_left hc Real.pi_pos.le
    have he:Real.pi*(uniformWidth/(4*Real.pi))=uniformWidth/4:=by field_simp [Real.pi_ne_zero]; ring
    rw [he] at h
    linarith [hi j,uniformWidth_le_half]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑ r∈A,(boxB^32*(4*Real.exp 1*Real.pi))*aliasWeight r:=by
      apply Finset.sum_le_sum
      intro r hrA
      obtain ⟨hr,hq⟩:=hA r hrA
      have h1:=alias_complexBox_weight8 k p r hp hp1 hq
      have h2:=complex_nonprincipal_spin_bound (2*k+1) (by omega) p r hr theta ht hθ hp hi hq i
      rw [norm_mul,norm_pow]
      have hh:=mul_le_mul h1 h2 (norm_nonneg _) (by
        have hb:=boxB_pos
        have hw:0≤aliasWeight r:=by unfold aliasWeight axisWeight; positivity
        positivity)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
    _= (boxB^32*(4*Real.exp 1*Real.pi)) * ∑ r∈A,aliasWeight r :=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (aliasWeight_sum_bound A) (by have hb:=boxB_pos; positivity)

#print axioms XuGap.ActualNativeComplexAliasSum.complexAliasArg_re
#print axioms XuGap.ActualNativeComplexAliasSum.complexAliasArg_im
#print axioms XuGap.ActualNativeComplexAliasSum.boxB_pos
#print axioms XuGap.ActualNativeComplexAliasSum.alias_entire_box_bound
#print axioms XuGap.ActualNativeComplexAliasSum.alias_complexBox_weight8
#print axioms XuGap.ActualNativeComplexAliasSum.complex_nonprincipal_spin_bound
#print axioms XuGap.ActualNativeComplexAliasSum.complex_nonprincipal_sum_bound
end
end XuGap.ActualNativeComplexAliasSum
