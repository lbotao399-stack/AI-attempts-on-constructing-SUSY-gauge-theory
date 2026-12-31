import ChargeLimit.CenterMultiply

/-! Use the article's right Leibniz rule. The quadratic and trace
terms are even, including before taking the top coefficient. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

lemma delta_mul (i : Component N) (X Y : Grassmann N) :
    delta i (X * Y) = X * delta i Y + delta i X * Finite.flip N Y := by
  simp only [delta_eq,Paper.deriv_mul,smul_add,Finset.sum_add_distrib,Finset.sum_mul,
    Finset.mul_sum,mul_smul_comm,smul_mul_assoc,Finite.flip]

def even (Y : Grassmann N) := Finite.flip N Y = Y

lemma even_form (M : FieldOp N) : even (form M) := by
  rw [even,Finite.flip,subst_form]
  simp

lemma quadratic_even (D : FieldOp N) : even (quadratic D) := by
  rw [even,quadratic,map_add,map_smul,map_one,show Finite.flip N (form (C N * D)) = _
    from even_form (C N * D)]

lemma even_append {Y : Grassmann N} (h : even Y) (i : Component N) (X : Grassmann N) :
    append i (X * Y) = X * append i Y + delta i X * Y := by
  rw [append_eq,append_eq,delta_mul,mul_add,mul_assoc,h,add_assoc]

end ChargeLimit.Center
