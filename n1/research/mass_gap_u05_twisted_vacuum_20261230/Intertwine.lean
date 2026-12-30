import TwistedVacuum.Filled

/-! The relation tested by all words is stable under matching left actions. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
variable {F : Fermions Q A} {G : Fermions Q B} {occ : Q → Bool}
variable {X X' : A} {Y Y' : B}

def Aligned (F : Fermions Q A) (G : Fermions Q B) (X : A) (Y : B) : Prop :=
  ∀ w, F.vacuum (word F w * X) = G.vacuum (word G w * Y)

def Implements (F : Fermions Q A) (G : Fermions Q B) (X : A) (Y : B) : Prop :=
  ∀ ⦃U V⦄, Aligned F G U V → Aligned F G (X * U) (Y * V)

theorem Implements.read [DecidableEq Q] (h : Implements F G X Y)
    (hf : Filled F occ) (hg : Filled G occ) :
    F.vacuum X = G.vacuum Y := by
  have a : Aligned F G 1 1 := fun w => by rw [mul_one,mul_one,filled_words hf hg]
  simpa only [show word F [] = 1 from rfl,show word G [] = 1 from rfl,one_mul,
    mul_one] using h a []

theorem implements_letter (F : Fermions Q A) (G : Fermions Q B) (u : Letter Q) :
    Implements F G (letter F u) (letter G u) := by
  intro U V a w
  simpa only [word_append,word_cons,show word F [] = 1 from rfl,
    show word G [] = 1 from rfl,mul_one,mul_assoc] using a (w ++ [u])

theorem implements_one (F : Fermions Q A) (G : Fermions Q B) : Implements F G 1 1 := by
  intro U V a
  rwa [one_mul,one_mul]

theorem implements_zero (F : Fermions Q A) (G : Fermions Q B) : Implements F G 0 0 := by
  intro U V _ w
  simp

theorem Implements.add (h : Implements F G X Y) (g : Implements F G X' Y') :
    Implements F G (X + X') (Y + Y') := by
  intro U V e w
  simp only [add_mul,mul_add,map_add,h e w,g e w]

theorem Implements.mul (h : Implements F G X Y) (g : Implements F G X' Y') :
    Implements F G (X * X') (Y * Y') := by
  intro U V e
  simpa only [mul_assoc] using h (g e)

theorem Implements.scale (c : ℂ) (h : Implements F G X Y) :
    Implements F G (c • X) (c • Y) := by
  intro U V e w
  simp only [smul_mul_assoc,mul_smul_comm,map_smul,h e w]

theorem Implements.pow (h : Implements F G X Y) (m : ℕ) : Implements F G (X ^ m) (Y ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero]
    exact implements_one F G
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

theorem implements_sum {ι : Type} [Fintype ι] {u : ι → A} {v : ι → B}
    (h : ∀ i, Implements F G (u i) (v i)) : Implements F G (∑ i, u i) (∑ i, v i) := by
  intro U V e w
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i e w)

#print axioms TwistedVacuum.Aligned
#print axioms TwistedVacuum.Implements
#print axioms TwistedVacuum.Implements.read
#print axioms TwistedVacuum.implements_letter
#print axioms TwistedVacuum.implements_one
#print axioms TwistedVacuum.implements_zero
#print axioms TwistedVacuum.Implements.add
#print axioms TwistedVacuum.Implements.mul
#print axioms TwistedVacuum.Implements.scale
#print axioms TwistedVacuum.Implements.pow
#print axioms TwistedVacuum.implements_sum

end TwistedVacuum
end
