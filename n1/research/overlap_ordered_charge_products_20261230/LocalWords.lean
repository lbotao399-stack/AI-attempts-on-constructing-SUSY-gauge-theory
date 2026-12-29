import Mathlib

/-!
# Local words on an invariant domain

A family is indexed by the entire tuple of radii. Multiplication is
composition in the displayed order. Coefficients are fixed scalars.
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

abbrev Family (I E : Type) [AddCommGroup E] [Module ℂ E] :=
  I → Module.End ℂ E

def constOp (I : Type) (A : Module.End ℂ E) : Family I E := fun _ => A

/-- Local polynomials in the designated generators, including the empty word. -/
inductive Poly (L : Set (Family I E)) : Family I E → Prop
  | gen {A} : A ∈ L → Poly L A
  | unit : Poly L 1
  | plus {A B} : Poly L A → Poly L B → Poly L (A + B)
  | mul {A B} : Poly L A → Poly L B → Poly L (A * B)
  | scalar (c : ℂ) {A} : Poly L A → Poly L (c • A)

/-- Push a charge through a word. The second output carries the parity twist. -/
def Push (L : Set (Family I E)) (Q A : Family I E) : Prop :=
  ∃ D B, Poly L D ∧ Poly L B ∧ Q * A = D + B * Q

theorem push_poly {L : Set (Family I E)} {Q : Family I E}
    (base : ∀ A ∈ L, Push L Q A) {A} (h : Poly L A) : Push L Q A := by
  induction h with
  | gen ha => exact base _ ha
  | unit =>
    have z : Poly L 0 := by simpa using Poly.scalar (L := L) 0 Poly.unit
    exact ⟨0, 1, z, .unit, by simp⟩
  | plus ha hb ia ib =>
    obtain ⟨D, B, hd, hp, eq⟩ := ia
    obtain ⟨F, C, hf, hc, eq'⟩ := ib
    exact ⟨D + F, B + C, .plus hd hf, .plus hp hc, by rw [mul_add, eq, eq', add_mul]; abel⟩
  | @mul X Y hx hy ix iy =>
    obtain ⟨D, B, hd, hp, eq⟩ := ix
    obtain ⟨F, C, hf, hc, eq'⟩ := iy
    exact ⟨D * Y + B * F, B * C, .plus (.mul hd hy) (.mul hp hf), .mul hp hc, by
      rw [← mul_assoc, eq, add_mul, mul_assoc B, eq', mul_add, ← mul_assoc B, add_assoc]⟩
  | scalar c ha ia =>
    obtain ⟨D, B, hd, hp, eq⟩ := ia
    exact ⟨c • D, c • B, .scalar c hd, .scalar c hp, by
      rw [mul_smul_comm, eq, smul_add, smul_mul_assoc]⟩

#print axioms LocalCharge.Family
#print axioms LocalCharge.constOp
#print axioms LocalCharge.Push
#print axioms LocalCharge.push_poly
#print axioms LocalCharge.Poly
end LocalCharge
