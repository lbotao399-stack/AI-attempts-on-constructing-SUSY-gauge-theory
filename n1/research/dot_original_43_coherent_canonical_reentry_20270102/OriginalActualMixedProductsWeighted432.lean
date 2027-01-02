import OriginalActualMixedProducts432
import OriginalActualInverseWordWeighted432
import OriginalActualMixedPhysicalRowsFixedOrder432
import Mathlib.Tactic
/-! Fixed-order complete actual split product price with a single
physical root directional transfer and a genuine shell sum. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedProductsWeighted432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
 OriginalActualMixedPhysicalRowsFixedOrder432 OriginalActualMixedProducts432
 OriginalActualInverseWordWeighted432
variable {M:Type*}{G:Type}[Fintype G][DecidableEq G]

omit [DecidableEq G] in
theorem actual_mixed_matrix_product_budget (A B:List M→Matrix G G ℝ)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T C K S:ℝ)(k:ℕ)(l:List M)(hl:l.length≤k)
    (hρ:0≤ρ)(hT:1≤T)(hC:0≤C)(hK:0≤K)(hS:0≤S)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (htri:∀x y z,d x z≤d x y+d y z)
    (hA:∀p,p.length≤k→∀x y,|A p x y|≤C*τ x^p.length*Real.exp (-((k:ℝ)+2)*ρ*d x y))
    (hB:∀p,p.length≤k→∀x y,|B p x y|≤K*τ x^p.length*Real.exp (-ρ*d x y))
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤S)(x y:G):
    |mixedMatProd A B l x y|≤(2:ℝ)^k*C*K*T^k*S*τ x^l.length*Real.exp (-ρ*d x y):=by
  have htau:=hτ x
  let D:=C*K*T^k*S*τ x^l.length*Real.exp (-ρ*d x y)
  have hD:0≤D:=by dsimp [D];positivity
  have hT0:0≤T:=by linarith
  have hp(p:List M×List M)(hp:p∈splitMarks l):
      |(A p.1*B p.2) x y|≤D:=by
    have hlen:p.1.length+p.2.length=l.length:=by simpa using (splitMarks_order l p hp).length_eq
    have hp1:p.1.length≤k:=by omega
    have hp2:p.2.length≤k:=by omega
    have hh:=actual_root_matrix_product (A p.1) (B p.2) d τ ρ C K T S
      p.1.length p.2.length k hp2 hρ hC hK hT0 hτ hd hmove htri (hA p.1 hp1) (hB p.2 hp2) hShell x y
    rw [hlen] at hh
    apply hh.trans
    have ht:=pow_le_pow_right₀ hT hp2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (mul_nonneg hC hK)) hS) (pow_nonneg htau _)) (Real.exp_nonneg _)
  unfold mixedMatProd
  calc
    _≤splitSum (fun p q=>|(A p*B q) x y|) (splitMarks l):=splitSum_abs _ _
    _≤splitSum (fun _ _=>D) (splitMarks l):=splitSum_mono _ _ _ hp
    _=(2:ℝ)^l.length*D:=splitSum_const l D
    _≤(2:ℝ)^k*D:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hD
    _=_:=by dsimp [D];ring

omit [DecidableEq G] in
set_option maxHeartbeats 150000 in
theorem actual_mixed_vector_product_budget (A:List M→Matrix G G ℝ)(v:List M→G→ℝ)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T C K S:ℝ)(k:ℕ)(l:List M)(hl:l.length≤k)
    (hρ:0≤ρ)(hT:1≤T)(hC:0≤C)(hK:0≤K)(hS:0≤S)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (hA:∀p,p.length≤k→∀x y,|A p x y|≤C*τ x^p.length*Real.exp (-((k:ℝ)+1)*ρ*d x y))
    (hv:∀p,p.length≤k→∀x,|v p x|≤K*τ x^p.length)
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤S)(x:G):
    |mixedMatVec A v l x|≤(2:ℝ)^k*C*K*T^k*S*τ x^l.length:=by
  have htau:=hτ x
  have hT0:0≤T:=by linarith
  let D:=C*K*T^k*τ x^l.length
  have hD:0≤D:=by dsimp [D];positivity
  have hp (p:List M×List M)(hp:p∈splitMarks l):
      |(A p.1*ᵥv p.2) x|≤D*S:=by
    have hlen:p.1.length+p.2.length=l.length:=by simpa using (splitMarks_order l p hp).length_eq
    have hp1:p.1.length≤k:=by omega
    have hp2:p.2.length≤k:=by omega
    have hter (y:G):|A p.1 x y*v p.2 y|≤D*Real.exp (-ρ*d x y):=by
      have hty:=hτ y
      have hpw:τ y^p.2.length≤τ x^p.2.length*T^p.2.length*Real.exp ((p.2.length:ℝ)*ρ*d x y):=by
        have he:Real.exp (ρ*d x y)^p.2.length=Real.exp ((p.2.length:ℝ)*ρ*d x y):=by
          rw [←Real.exp_nat_mul,mul_assoc]
        calc
          _≤(τ x*T*Real.exp (ρ*d x y))^p.2.length:=pow_le_pow_left₀ hty (hmove x y) _
          _=_:=by rw [mul_pow,mul_pow,he]
      have hlen':(p.2.length:ℝ)≤k:=by exact_mod_cast hp2
      have he:Real.exp (-((k:ℝ)+1)*ρ*d x y)*Real.exp ((p.2.length:ℝ)*ρ*d x y)≤Real.exp (-ρ*d x y):=by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hlen') hρ) (hd x y)]
      rw [abs_mul]
      calc
        _≤(C*τ x^p.1.length*Real.exp (-((k:ℝ)+1)*ρ*d x y))*(K*τ y^p.2.length):=
          mul_le_mul (hA p.1 hp1 x y) (hv p.2 hp2 y) (abs_nonneg _) (by positivity)
        _≤(C*τ x^p.1.length*Real.exp (-((k:ℝ)+1)*ρ*d x y))*(K*(τ x^p.2.length*T^p.2.length*Real.exp ((p.2.length:ℝ)*ρ*d x y))):=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpw hK
        _=C*K*T^p.2.length*τ x^l.length*(Real.exp (-((k:ℝ)+1)*ρ*d x y)*Real.exp ((p.2.length:ℝ)*ρ*d x y)):=by rw [←hlen,pow_add];ring
        _≤_:=by
          have hTpow:=pow_le_pow_right₀ hT hp2
          dsimp [D]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTpow (mul_nonneg hC hK))
            (pow_nonneg htau _)) he (by positivity) (by positivity)
    rw [Matrix.mulVec,dotProduct]
    calc
      _≤∑y:G,|A p.1 x y*v p.2 y|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑y:G,D*Real.exp (-ρ*d x y):=Finset.sum_le_sum fun y _=>hter y
      _≤D*S:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hShell x) hD
  unfold mixedMatVec
  calc
    _≤splitSum (fun p q=>|(A p*ᵥv q) x|) (splitMarks l):=splitSum_abs _ _
    _≤splitSum (fun _ _=>D*S) (splitMarks l):=splitSum_mono _ _ _ hp
    _=(2:ℝ)^l.length*(D*S):=splitSum_const l _
    _≤(2:ℝ)^k*(D*S):=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (mul_nonneg hD hS)
    _=_:=by dsimp [D];ring

end XuGap.OriginalActualMixedProductsWeighted432
#print axioms XuGap.OriginalActualMixedProductsWeighted432.actual_mixed_matrix_product_budget
#print axioms XuGap.OriginalActualMixedProductsWeighted432.actual_mixed_vector_product_budget
