import XuGap.CrossedEvaluation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The coefficient inner product

For a list of distinct slots, take all ordered subwords, including
the empty one. This form is conjugate linear in the left argument.
-/

variable {I : Type} [DecidableEq I]

def formAt (F G : Ket I) : List I → Bra I → ℂ
  | [],a => conj (F a) * G a
  | i::l,a => formAt F G l a + formAt F G l (raw (unitRow i) a)

theorem form_smul (F G : Ket I) (l : List I) (a : Bra I) (c : ℂ) :
    formAt F G l (c • a) = conj c * c * formAt F G l a := by
  induction l generalizing a with
  | nil => simp only [formAt,map_smul,smul_eq_mul,map_mul]; ring
  | cons i l ih => rw [formAt,formAt,map_smul,ih,ih,mul_add]

theorem form_sign (F G : Ket I) (l : List I) (a : Bra I) :
    formAt F G l (-a) = formAt F G l a := by
  simpa only [neg_one_smul,map_neg,map_one,neg_mul_neg,one_mul]
    using form_smul F G l a (-1)

theorem form_perm (F G : Ket I) {l k : List I} (h : l.Perm k) (a : Bra I) :
    formAt F G l a = formAt F G k a := by
  induction h generalizing a with
  | nil => rfl
  | cons i _ ih => rw [formAt,formAt,ih,ih]
  | swap i j l =>
    simp only [formAt]
    rw [raw_anti (unitRow j) (unitRow i),form_sign]
    abel
  | trans _ _ ih jh => exact (ih a).trans (jh a)

theorem form_conj (F G : Ket I) (l : List I) (a : Bra I) :
    conj (formAt F G l a) = formAt G F l a := by
  induction l generalizing a with
  | nil => rw [formAt,formAt,map_mul,starRingEnd_self_apply,mul_comm]
  | cons i l ih => rw [formAt,formAt,map_add,ih,ih]

def pairingAt (l : List I) (a : Bra I) (F : Ket I) : Ket I →ₗ[ℂ] ℂ where
  toFun G := formAt F G l a
  map_add' G H := by
    induction l generalizing a with
    | nil => rw [formAt,formAt,formAt,LinearMap.add_apply,mul_add]
    | cons i l ih => rw [formAt,formAt,formAt,ih,ih]; abel
  map_smul' c G := by
    rw [RingHom.id_apply]
    induction l generalizing a with
    | nil => rw [formAt,formAt,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]; ring
    | cons i l ih => rw [formAt,formAt,ih,ih,smul_add]

theorem pairing_apply (l : List I) (a : Bra I) (F G : Ket I) :
    pairingAt l a F G = formAt F G l a := rfl

#print axioms XuGap.OriginalMeasure.Occupied.form_smul
#print axioms XuGap.OriginalMeasure.Occupied.form_sign
#print axioms XuGap.OriginalMeasure.Occupied.form_perm
#print axioms XuGap.OriginalMeasure.Occupied.form_conj
#print axioms XuGap.OriginalMeasure.Occupied.pairing_apply

end XuGap.OriginalMeasure.Occupied
