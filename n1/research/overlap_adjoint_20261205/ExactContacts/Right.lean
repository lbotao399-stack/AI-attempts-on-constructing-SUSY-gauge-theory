import ExactContacts.Diagonal

/-!
# The right recursion in the original free algebra

Reflection reverses the product. A cut counted from the right is the
ordinary cut followed by parity. It commutes with every left cut.
-/

noncomputable section
namespace ExactContacts

variable {X : Type} (o : X → Bool)

def rightCut (r : X → ℂ) : Module.End ℂ (FreeAlgebra ℂ X) :=
  (diagonal (pass o)).toLinearMap.comp (cut o r)

theorem right_apply (r : X → ℂ) (P : FreeAlgebra ℂ X) :
    rightCut o r P = diagonal (pass o) (cut o r P) := rfl

theorem right_one (r : X → ℂ) : rightCut o r 1 = 0 := by
  rw [right_apply,cut_one,map_zero]

theorem right_cons (r : X → ℂ) (x : X) (P : FreeAlgebra ℂ X) :
    rightCut o r (FreeAlgebra.ι ℂ x * P) =
      r x • diagonal (pass o) P + FreeAlgebra.ι ℂ x * rightCut o r P := by
  rw [right_apply,cut_cons,map_add,map_smul,map_smul,map_mul,scale_letter,smul_mul_assoc,
    smul_smul,pass_sq,one_smul,right_apply]

theorem parity_parity (P : FreeAlgebra ℂ X) :
    diagonal (pass o) (diagonal (pass o) P) = P := by
  induction P using by_letters with
  | one => rw [map_one,map_one]
  | cons x P ih => rw [map_mul,map_mul,ih,scale_letter,map_smul,scale_letter,smul_smul,
      pass_sq,one_smul]
  | add P Q hp hq => rw [map_add,map_add,hp,hq]
  | smul c P hp => rw [map_smul,map_smul,hp]

theorem cut_last (r : X → ℂ) (P : FreeAlgebra ℂ X) (y : X) :
    cut o r (P * FreeAlgebra.ι ℂ y) =
      cut o r P * FreeAlgebra.ι ℂ y + r y • diagonal (pass o) P := by
  induction P using by_letters with
  | one =>
    rw [one_mul,cut_one,zero_mul,zero_add,map_one]
    simpa only [mul_one,cut_one,mul_zero,smul_zero,add_zero] using cut_cons o r y 1
  | cons x P ih =>
    rw [mul_assoc,cut_cons,ih,cut_cons,map_mul,scale_letter,smul_mul_assoc,
        mul_add,mul_smul_comm,smul_add,add_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc,
        smul_comm _ (r y)]
    abel
  | add P Q hp hq =>
    simp only [add_mul,map_add,hp,hq,smul_add]
    abel
  | smul c P hp =>
    rw [smul_mul_assoc,map_smul,hp,map_smul,map_smul,smul_add,smul_mul_assoc,smul_comm c (r y)]

theorem right_last (r : X → ℂ) (P : FreeAlgebra ℂ X) (y : X) :
    rightCut o r (P * FreeAlgebra.ι ℂ y) =
      r y • P + pass o y • (rightCut o r P * FreeAlgebra.ι ℂ y) := by
  rw [right_apply,cut_last,map_add,map_smul,parity_parity,map_mul,scale_letter,mul_smul_comm,
    right_apply,add_comm]

theorem cut_parity {r : X → ℂ} (hr : Fermionic o r) (P : FreeAlgebra ℂ X) :
    cut o r (diagonal (pass o) P) = -diagonal (pass o) (cut o r P) := by
  induction P using by_letters with
  | one => simp only [map_one,cut_one,map_zero,neg_zero]
  | cons x P ih =>
    simp only [map_mul,scale_letter,smul_mul_assoc,map_smul,cut_cons,ih,map_add]
    cases e : o x with
    | false => simp [pass,e,hr x e]
    | true => simp [pass,e]; abel
  | add P Q hp hq => simp only [map_add,hp,hq,neg_add]
  | smul c P hp => simp only [map_smul,hp,smul_neg]

theorem cut_right {r s : X → ℂ} (hr : Fermionic o r) (hs : Fermionic o s)
    (P : FreeAlgebra ℂ X) :
    cut o r (rightCut o s P) = rightCut o s (cut o r P) := by
  rw [right_apply,cut_parity o hr,cut_anti o hr hs,map_neg,neg_neg,right_apply]

variable {o} {B : X → X → ℂ}

theorem Supported.col (h : Supported o B) (y : X) : Fermionic o (fun x => B x y) := by
  intro x e; simp [h.even x e]

theorem wick_last (h : Supported o B) (P : FreeAlgebra ℂ X) (y : X) :
    wick o B (P * FreeAlgebra.ι ℂ y) =
      wick o B P * FreeAlgebra.ι ℂ y - rightCut o (fun x => B x y) (wick o B P) := by
  induction P using by_letters with
  | one => rw [wick_one,right_one,sub_zero,one_mul]
           simpa only [mul_one,wick_one,cut_one,sub_zero] using wick_cons o B y 1
  | cons x P ih =>
    rw [mul_assoc,wick_cons,ih,wick_cons,mul_sub,map_sub,cut_last,cut_right o (h.row x) (h.col y),
      sub_mul,map_sub,right_cons,mul_assoc]
    abel
  | add P Q hp hq =>
    simp only [add_mul,map_add,hp,hq]
    abel
  | smul c P hp => rw [smul_mul_assoc,map_smul,hp,map_smul,map_smul,smul_mul_assoc,smul_sub]

end ExactContacts
