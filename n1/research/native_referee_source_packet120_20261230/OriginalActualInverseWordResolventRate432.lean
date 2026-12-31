import OriginalActualInverseWordWeighted432
import Mathlib.Tactic
/-! Exact positive-order native inverse words give the original
t/(1+u)^2 ratio, with one fixed-order finite constant. No volume or
history-dependent factor. -/
noncomputable section
namespace XuGap.OriginalActualInverseWordResolventRate432
open OriginalActualOrderedInverseWords432 OriginalActualOrderedInverseCounts432
 OriginalActualInverseWordWeighted432
variable {M:Type*}

theorem actual_chainPrice_scale (B K t T S u:ℝ)(hu:u≠0)(w:Word M):
    chainPrice (B/u) K t T S w=
      chainPrice B K 1 T S w*t^countA w/u^countInv w:=by
  induction w with
  | nil=>simp [chainPrice,countA,countInv]
  | cons p w ih=>
    cases p <;> simp only [chainPrice,piecePrice,countA,countInv,ih,pow_add,pow_one,mul_one]
    all_goals field_simp [hu]

theorem actual_positive_word_resolvent_rate (B K t T S u:ℝ)
    (hB:0≤B)(hK:0≤K)(ht:0≤t)(ht1:t≤1)(hT:0≤T)(hS:0≤S)(hu:0≤u)
    (l:List M)(hl:l≠[])(p:Bool×Word M)(hp:p∈inverseWords l):
    chainPrice (B/(1+u)) K t T S p.2≤
      chainPrice B K 1 T S p.2*t/(1+u)^2:=by
  obtain ⟨ha,hak,hi⟩:=actual_positive_inverse_word_power l hl p hp
  have h1:0<1+u:=by linarith
  have htPow:t^countA p.2≤t:=by
    calc
      _≤t^1:=pow_le_pow_of_le_one ht ht1 ha
      _=_:=pow_one _
  have huPow:(1+u)^2≤(1+u)^countInv p.2:=pow_le_pow_right₀ (by linarith) (by omega)
  rw [actual_chainPrice_scale B K t T S (1+u) h1.ne' p.2]
  let P:=chainPrice B K 1 T S p.2
  have hP:0≤P:=chainPrice_nonneg B K 1 T S hB hK zero_le_one hT hS p.2
  have htop: P*t^countA p.2≤P*t:=mul_le_mul_of_nonneg_left htPow hP
  have hbottom:0<(1+u)^countInv p.2:=pow_pos h1 _
  calc
    _≤P*t/(1+u)^countInv p.2:=div_le_div_of_nonneg_right htop hbottom.le
    _≤_:=div_le_div_of_nonneg_left (mul_nonneg hP ht) (pow_pos h1 _) huPow

end XuGap.OriginalActualInverseWordResolventRate432
#print axioms XuGap.OriginalActualInverseWordResolventRate432.actual_chainPrice_scale
#print axioms XuGap.OriginalActualInverseWordResolventRate432.actual_positive_word_resolvent_rate
