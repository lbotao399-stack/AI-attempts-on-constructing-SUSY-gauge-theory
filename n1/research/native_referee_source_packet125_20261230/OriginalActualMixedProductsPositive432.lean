import OriginalActualMixedProductsWeighted432
import Mathlib.Tactic
/-! Physical positive-order price survives every complete ordered matrix split.
This will be used for the actual mixed covariance/window correction, where
one factor is the same exterior defect and every nonempty placement carries t. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedProductsPositive432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
 OriginalActualMixedPhysicalRowsFixedOrder432 OriginalActualMixedProducts432
 OriginalActualInverseWordWeighted432
variable {M:Type*}{G:Type}[Fintype G][DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem physicalCap_split_mul (C K t:ℝ)(hC:0≤C)(hK:0≤K)(ht:0≤t)(ht1:t≤1)
    (l:List M)(p:List M×List M)(hp:p∈splitMarks l):
    physicalCap C t p.1*physicalCap K t p.2≤physicalCap (C*K) t l:=by
  have h:p.1.length+p.2.length=l.length:=by simpa using (splitMarks_order l p hp).length_eq
  by_cases hp1:p.1=[]
  · by_cases hp2:p.2=[]
    · have hl:l=[]:=by simpa [hp1,hp2] using h.symm
      simp [physicalCap,hp1,hp2,hl]
    · have hl:l≠[]:=by intro hl; apply hp2; simpa [hp1,hl] using h
      simp [physicalCap,hp1,hp2,hl,mul_assoc]
  · by_cases hp2:p.2=[]
    · have hl:l≠[]:=by intro hl; apply hp1; simpa [hp2,hl] using h
      simp [physicalCap,hp1,hp2,hl,mul_left_comm,mul_comm]
    · have hl:l≠[]:=by
        intro hl
        have hh:p.1.length=0:=by rw [hl,List.length_nil] at h; omega
        exact hp1 (List.length_eq_zero_iff.mp hh)
      simp only [physicalCap,if_neg hp1,if_neg hp2,if_neg hl]
      have hpw:t*t≤t:=mul_le_of_le_one_right ht ht1
      calc
        (C*t)*(K*t)=C*K*(t*t):=by ring
        _≤C*K*t:=mul_le_mul_of_nonneg_left hpw (mul_nonneg hC hK)

omit [DecidableEq G] in
theorem actual_mixed_positive_matrix_product_budget (A B:List M→Matrix G G ℝ)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T C K S t:ℝ)(k:ℕ)(l:List M)(hl:l.length≤k)
    (hρ:0≤ρ)(hT:1≤T)(hC:0≤C)(hK:0≤K)(hS:0≤S)(ht:0≤t)(ht1:t≤1)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (htri:∀x y z,d x z≤d x y+d y z)
    (hA:∀p,p.length≤k→∀x y,|A p x y|≤physicalCap C t p*τ x^p.length*Real.exp (-((k:ℝ)+2)*ρ*d x y))
    (hB:∀p,p.length≤k→∀x y,|B p x y|≤physicalCap K t p*τ x^p.length*Real.exp (-ρ*d x y))
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤S)(x y:G):
    |mixedMatProd A B l x y|≤(2:ℝ)^k*physicalCap (C*K) t l*T^k*S*τ x^l.length*Real.exp (-ρ*d x y):=by
  have htau:=hτ x
  have hc:=physicalCap_nonneg (C*K) t (mul_nonneg hC hK) ht l
  let D:=physicalCap (C*K) t l*T^k*S*τ x^l.length*Real.exp (-ρ*d x y)
  have hD:0≤D:=by dsimp [D];positivity
  have hT0:0≤T:=by linarith
  have hp(p:List M×List M)(hp:p∈splitMarks l):
      |(A p.1*B p.2) x y|≤D:=by
    have hlen:p.1.length+p.2.length=l.length:=by simpa using (splitMarks_order l p hp).length_eq
    have hp1:p.1.length≤k:=by omega
    have hp2:p.2.length≤k:=by omega
    have h1:=physicalCap_nonneg C t hC ht p.1
    have h2:=physicalCap_nonneg K t hK ht p.2
    have hh:=actual_root_matrix_product (A p.1) (B p.2) d τ ρ
      (physicalCap C t p.1) (physicalCap K t p.2) T S
      p.1.length p.2.length k hp2 hρ h1 h2 hT0 hτ hd hmove htri (hA p.1 hp1) (hB p.2 hp2) hShell x y
    rw [hlen] at hh
    apply hh.trans
    have hh' := mul_le_mul (physicalCap_split_mul C K t hC hK ht ht1 l p hp)
      (pow_le_pow_right₀ hT hp2) (pow_nonneg hT0 _) hc
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh' hS) (pow_nonneg htau _)) (Real.exp_nonneg _)
  unfold mixedMatProd
  calc
    _≤splitSum (fun p q=>|(A p*B q) x y|) (splitMarks l):=splitSum_abs _ _
    _≤splitSum (fun _ _=>D) (splitMarks l):=splitSum_mono _ _ _ hp
    _=(2:ℝ)^l.length*D:=splitSum_const l D
    _≤(2:ℝ)^k*D:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hD
    _=_:=by dsimp [D];ring
end XuGap.OriginalActualMixedProductsPositive432
#print axioms XuGap.OriginalActualMixedProductsPositive432.physicalCap_split_mul
#print axioms XuGap.OriginalActualMixedProductsPositive432.actual_mixed_positive_matrix_product_budget
