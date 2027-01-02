import ExactContacts.Substitution

/-! # Diagonal changes of generators and the sign of a pairing -/

noncomputable section
namespace ExactContacts
variable {X : Type}

def diagonal (s : X → ℂ) : FreeAlgebra ℂ X →ₐ[ℂ] FreeAlgebra ℂ X :=
  FreeAlgebra.lift ℂ (fun x => s x • FreeAlgebra.ι ℂ x)

def pull (s : X → ℂ) (B : X → X → ℂ) (x y : X) : ℂ := s x * s y * B x y

theorem scale_letter (s : X → ℂ) (x : X) :
    diagonal s (FreeAlgebra.ι ℂ x) = s x • FreeAlgebra.ι ℂ x :=
  FreeAlgebra.lift_ι_apply _ _

theorem diagonal_substitution (o : X → Bool) (s : X → ℂ) (B : X → X → ℂ) :
    Substitution o o (pull s B) B (diagonal s) (fun x => s x • B x) := by
  constructor
  · intro x P
    rw [scale_letter, smul_mul_assoc, map_smul, wick_cons, smul_sub, cut_smul,
      smul_mul_assoc]
  · intro x y P
    rw [scale_letter, smul_mul_assoc, map_smul, cut_cons, Pi.smul_apply, smul_eq_mul,
      smul_add, pull, smul_smul, smul_mul_assoc, smul_comm (s y) (pass o y)]
    rw [← mul_assoc, mul_comm (s y)]

theorem diagonal_wick (o : X → Bool) (s : X → ℂ) (B : X → X → ℂ)
    (P : FreeAlgebra ℂ X) :
    wick o B (diagonal s P) = diagonal s (wick o (pull s B) P) :=
  (diagonal_substitution o s B).wick_map P

theorem pull_neg {s : X → ℂ} {B : X → X → ℂ}
    (h : ∀ x y, B x y ≠ 0 → s x * s y = -1) : pull s B = -B := by
  funext x y
  by_cases d : B x y = 0
  · simp [pull,d]
  · simp [pull,h x y d]

theorem Supported.pull {o : X → Bool} {B : X → X → ℂ} (h : Supported o B) (s : X → ℂ) :
    Supported o (ExactContacts.pull s B) := by
  constructor
  · intro x y e; simp [ExactContacts.pull, h.row x y e]
  · intro x e; funext y; simp [ExactContacts.pull, h.even x e]

end ExactContacts
