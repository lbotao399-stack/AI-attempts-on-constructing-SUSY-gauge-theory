import YM.CF.Matter.Average
/-!
# Two half-turns

In the basis of `Slot` the outer vectors are reversed by `turnD`, the middle one by
`turnX`; `turnD` fixes the middle vector. Both elements have fourth power one.
-/
set_option autoImplicit false
noncomputable section
namespace YM.CF.SU
open Matrix
open scoped Matrix Kronecker BigOperators

def turnD : E := unitaryRow Complex.I 0 (by simp)
def turnX : E := unitaryRow 0 Complex.I (by simp)
lemma halfTurn_mid {a : Slot} (h : a.2=1) : halfTurn a=turnX := if_pos h
lemma halfTurn_outer {a : Slot} (h : a.2≠1) : halfTurn a=turnD := if_neg h
lemma turnX_mid {a : Slot} (h : a.2=1) (b) : (matter turnX).val b a = if b=a then -1 else 0 := by
  rw [← halfTurn_mid h]; exact halfTurn_entry a b
lemma turnD_outer {a : Slot} (h : a.2≠1) (b) : (matter turnD).val b a = if b=a then -1 else 0 := by
  rw [← halfTurn_outer h]; exact halfTurn_entry a b
lemma turnD_mid {a : Slot} (h : a.2=1) (b) : (matter turnD).val b a = if b=a then 1 else 0 := by
  obtain ⟨x,a⟩ := a; obtain ⟨y,b⟩ := b
  obtain rfl := Subsingleton.elim x y
  simp only at h; subst h
  rw [matter_matrix,triple,kroneckerMap_apply,one_apply_eq,one_mul]
  unfold turnD
  fin_cases b <;> simp [row_fund,each]
private lemma four {g : E} (h : fund g*fund g= -1) : g^4=1 := by
  have e : fund (g^4)=1 := by
    rw [pow_succ,pow_succ,pow_succ,pow_one,fund_mul,fund_mul,fund_mul,h,mul_assoc,h,neg_mul_neg,one_mul]
  exact Subtype.ext (Subtype.ext (e.trans fund_one.symm))
lemma turnD_four : turnD^4=1 := four (by
  rw [turnD,row_fund,Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp)
lemma turnX_four : turnX^4=1 := four (by
  rw [turnX,row_fund,Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp)
end YM.CF.SU
end
