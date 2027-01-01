import ColumnTwist.Fock

/-! Reference occupation and adjoints. Scalar phases act on the left and the antilinearity of the adjoint reverses them. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem phase_norm (r : State Q) : conj (phase r) * phase r = 1 := by
  rw [mul_comm,phase_unit]

theorem turn_four (M : Mat (State Q)) : turn (turn (turn (turn M))) = M := by
  ext r s
  simp only [at_state]
  calc
    _ = phase r ^ 4 * M r s * conj (phase s) ^ 4 := by ring
    _ = _ := by rw [← map_pow,phase_four,phase_four,map_one,one_mul,mul_one]

theorem turn_star (M : Mat (State Q)) : turn Mᴴ = (turn M)ᴴ := by
  ext r s
  simp only [at_state,Matrix.conjTranspose_apply,starRingEnd_apply,star_mul,star_star]
  rw [mul_assoc]

theorem turn_letter (r : State Q) (x : Letter Q) :
    turn (letter (bitFermions r) x) = sign x.1 • letter (bitFermions r) x := by
  rcases x with ⟨b,i⟩
  cases b <;> exact turn_act _ i

theorem turn_word (r : State Q) (l : List (Letter Q)) :
    turn (word (bitFermions r) l) = (l.map fun x => sign x.1).prod • word (bitFermions r) l := by
  induction l with
  | nil => simp [word]
  | cons a l h =>
    rw [word_cons,map_mul,h,turn_letter,List.map_cons,List.prod_cons]
    exact smul_mul_assoc _ _ _ |>.trans (by rw [mul_smul_comm,mul_smul])

theorem read_word (r : State Q) (l : List (Letter Q))
    (ne : (l.map fun x => sign x.1).prod ≠ 1) :
    (bitFermions r).vacuum (word (bitFermions r) l) = 0 := by
  have h := fixed_read (word (bitFermions r) l) r
  rw [turn_word,Matrix.smul_apply,smul_eq_mul] at h
  by_contra h₀
  exact ne ((mul_eq_right₀ h₀).mp h)

end ColumnTwist

#print axioms ColumnTwist.phase_norm
#print axioms ColumnTwist.turn_four
#print axioms ColumnTwist.turn_star
#print axioms ColumnTwist.turn_letter
#print axioms ColumnTwist.turn_word
#print axioms ColumnTwist.read_word
