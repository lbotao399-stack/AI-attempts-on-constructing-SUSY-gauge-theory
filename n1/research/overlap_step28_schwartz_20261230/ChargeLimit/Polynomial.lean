import ChargeLimit.Leibniz
import ChargeLimit.FiniteRank
import Mathlib.Tactic.Ring

/-! Linearization of the two nested actions, with the order of the two
cutoffs kept fixed. The conjugations in the mixed case matter. -/
noncomputable section
namespace ChargeLimit.Monomials
variable {D : Type*} [AddCommGroup D] [Module ℂ D]
    (J L K M : ℕ → EndD D) (i j : ℕ) (A : EndD D) (s : ℂ)

lemma delta_first (B C : EndD D) (x y : ℂ) :
    δ (x • B + y • C) A s = x • δ B A s + y • δ C A s := by
  simp only [δ,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,
    smul_comm s x,smul_comm s y]
  abel

lemma twice_first (x y : ℂ) :
    twice (x • J + y • L) K i j A s = x • twice J K i j A s + y • twice L K i j A s := by
  simp only [twice,Pi.add_apply,Pi.smul_apply,delta_first,δ_add,δ_scale,smul_add]
  abel

lemma twice_right (x y : ℂ) :
    twice J (x • K + y • M) i j A s = x • twice J K i j A s + y • twice J M i j A s := by
  simp only [twice,Pi.add_apply,Pi.smul_apply,delta_first,δ_add,δ_scale,smul_add]
  abel

variable (F : EndD D →ₗ[ℂ] ℂ) (d : ℂ)

lemma expand (x y a b : ℂ) :
    F (twice (x • J + y • L) (a • K + b • M) i j A s) =
      x*a*F (twice J K i j A s) + x*b*F (twice J M i j A s) +
      y*a*F (twice L K i j A s) + y*b*F (twice L M i j A s) := by
  rw [twice_first,twice_right,twice_right]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

lemma same_action :
    Row fun z y _ _ => F (twice (z • J + y • L) (z • K + y • M) i j A s) := by
  refine (second (F (twice J K i j A s))
    (F (twice J M i j A s) + F (twice L K i j A s)) (F (twice L M i j A s))).congr ?_
  intro z y w t
  rw [expand,mul_add,mul_comm y z,← add_assoc]

lemma mixed_action :
    Row fun z y _ t =>
      F (twice (z • J + y • L) (star z • K + star y • M) i j A s) - t*d := by
  refine (mixed (F (twice J K i j A s)) (F (twice J M i j A s))
    (F (twice L K i j A s)) (F (twice L M i j A s)) d).congr ?_
  intro z y w t
  rw [expand]

end ChargeLimit.Monomials
