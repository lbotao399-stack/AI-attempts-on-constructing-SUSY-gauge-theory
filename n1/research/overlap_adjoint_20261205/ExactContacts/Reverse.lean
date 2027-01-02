import ExactContacts.Right

/-!
# Antilinear reversal of an ordered polynomial

The two transformed arguments in the pairing occur in reversed order.
No commutation relation on the ambient algebra is used.
-/

noncomputable section
namespace ExactContacts

variable {X I : Type} [Fintype I]
variable {o : X → Bool} {B : X → X → ℂ}
  {T : FreeAlgebra ℂ X →ₛₗ[starRingEnd ℂ] FreeAlgebra ℂ X}
  {r : X → X → ℂ}

structure Reversal (o : X → Bool) (B : X → X → ℂ)
    (T : FreeAlgebra ℂ X →ₛₗ[starRingEnd ℂ] FreeAlgebra ℂ X)
    (r : X → X → ℂ) : Prop where
  one : T 1 = 1
  mul : ∀ P Q, T (P * Q) = T Q * T P
  create : ∀ x P, wick o B (P * T (FreeAlgebra.ι ℂ x)) =
    wick o B P * T (FreeAlgebra.ι ℂ x) - rightCut o (r x) (wick o B P)
  evaluate : ∀ x y P, rightCut o (r x) (P * T (FreeAlgebra.ι ℂ y)) =
    star (B x y) • P + pass o y • (rightCut o (r x) P * T (FreeAlgebra.ι ℂ y))

theorem Reversal.reflect_cut (h : Reversal o B T r) (x : X) (P : FreeAlgebra ℂ X) :
    rightCut o (r x) (T P) = T (cut o (B x) P) := by
  induction P using by_letters with
  | one => rw [h.one,right_one,cut_one,map_zero]
  | cons y P ih =>
    rw [h.mul,h.evaluate,ih,cut_cons,map_add,map_smulₛₗ,map_smulₛₗ,h.mul]
    cases e : o y <;> simp [pass,e]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | smul c P hp => simp only [map_smulₛₗ,RingHom.id_apply,hp]

theorem Reversal.reflect_wick (h : Reversal o B T r) (P : FreeAlgebra ℂ X) :
    wick o B (T P) = T (wick o B P) := by
  induction P using by_letters with
  | one => rw [h.one,wick_one,h.one]
  | cons y P ih => rw [h.mul,h.create,ih,h.reflect_cut,wick_cons,map_sub,h.mul]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | smul c P hp => simp only [map_smulₛₗ,RingHom.id_apply,hp]

def column (B : X → X → ℂ) (v : I → ℂ) (g : I → X) : X → ℂ :=
  ∑ i, v i • (fun x => B x (g i))

theorem column_apply (B : X → X → ℂ) (v : I → ℂ) (g : I → X) (x : X) :
    column B v g x = ∑ i, v i * B x (g i) := by
  simp only [column,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem last_form (h : Supported o B) (v : I → ℂ) (g : I → X)
    (P : FreeAlgebra ℂ X) :
    wick o B (P * form v g) =
      wick o B P * form v g - rightCut o (column B v g) (wick o B P) := by
  simp only [form,column,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,wick_last h,
    right_apply,cut_sum,cut_smul,smul_sub,Finset.sum_sub_distrib]

theorem right_form (o : X → Bool) (s : X → ℂ) (v : I → ℂ) (g : I → X)
    (c : ℂ) (h : ∀ i, pass o (g i) = c) (P : FreeAlgebra ℂ X) :
    rightCut o s (P * form v g) =
      (∑ i, v i * s (g i)) • P + c • (rightCut o s P * form v g) := by
  simp only [form,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,right_last,h,smul_add,
    Finset.sum_add_distrib,Finset.sum_smul,mul_smul,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem form_reversal (h : Supported o B) (v : X → I → ℂ) (g : X → I → X)
    (h1 : T 1 = 1) (hm : ∀ P Q, T (P * Q) = T Q * T P)
    (hp : ∀ y i, o (g y i) = o y)
    (ht : ∀ x, T (FreeAlgebra.ι ℂ x) = form (v x) (g x))
    (hb : ∀ x y, star (B x y) = ∑ i, v y i * column B (v x) (g x) (g y i)) :
    Reversal o B T (fun x => column B (v x) (g x)) := by
  refine ⟨h1,hm,?_,?_⟩
  · intro x P; rw [ht,last_form h]
  · intro x y P
    rw [ht,hb,right_form o _ _ _ (pass o y) (fun i => by simp [pass,hp])]

end ExactContacts
