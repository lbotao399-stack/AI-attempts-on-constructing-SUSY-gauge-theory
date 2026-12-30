import TwistedVacuum.Algebra

/-! Moving a killer to the right proves uniqueness of all filled-state word readings. -/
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
variable [DecidableEq Q]

theorem transport_letter (hf : Filled F occ) (hg : Filled G occ) (u : Letter Q)
    (hu : u.1 = occ u.2) (m : ℕ)
    (ih : ∀ w : List (Letter Q), w.length < m → F.vacuum (word F w) = G.vacuum (word G w))
    (p s : List (Letter Q)) (hle : p.length + 1 + s.length ≤ m) :
    F.vacuum (word F p * letter F u * word F s) =
      G.vacuum (word G p * letter G u * word G s) := by
  induction s generalizing p with
  | nil =>
    have e : word F [] = 1 := rfl
    have d : word G [] = 1 := rfl
    rw [e,d,mul_one,mul_one,hf.right u hu,hg.right u hu]
  | cons v s hs =>
    simp only [List.length_cons] at hle
    have shorter := ih (p ++ s) (by rw [List.length_append]; omega)
    have slide := hs (p ++ [v]) (by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega)
    rw [word_append,word_append] at shorter
    simp only [word_append,word_cons,show word F [] = 1 from rfl,
      show word G [] = 1 from rfl,mul_one,mul_assoc] at slide
    rw [word_cons,word_cons,move_one hf,move_one hg,shorter]
    simp only [mul_assoc,slide]

theorem filled_words (hf : Filled F occ) (hg : Filled G occ) (w : List (Letter Q)) :
    F.vacuum (word F w) = G.vacuum (word G w) := by
  suffices eq : ∀ m, ∀ z : List (Letter Q), z.length = m →
      F.vacuum (word F z) = G.vacuum (word G z) from eq _ w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro z hm
    cases z with
    | nil => exact hf.normalized.trans hg.normalized.symm
    | cons u s =>
      rw [word_cons,word_cons]
      by_cases e : u.1 = occ u.2
      · have h := transport_letter hf hg u e m (fun v hv => ih v.length hv v rfl)
          [] s (by simp at hm ⊢; omega)
        simpa only [show word F [] = 1 from rfl,show word G [] = 1 from rfl,one_mul] using h
      · rw [hf.left u e,hg.left u e]

#print axioms TwistedVacuum.transport_letter
#print axioms TwistedVacuum.filled_words

end TwistedVacuum
end
