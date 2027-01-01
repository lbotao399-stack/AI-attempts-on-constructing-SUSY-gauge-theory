import ColumnTwist.Cross

/-! A triangular column operation with no restriction on magnitude. The vacuum coefficient and the charge of the suffix are preserved. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (r : State Q) (X : Mat Q) (p : Q × Q) (K : Mat (State Q))

def step : Mat (State Q) :=
  if r p.1 = false ∧ r p.2 = true then
    1 + X p.1 p.2 • (act true p.1 * act false p.2)
  else 1

theorem step_turn : turn (step r X p) = step r X p := by
  unfold step
  split
  · rw [map_add,map_one,map_smul,map_mul,turn_act,turn_act,smul_mul_smul_comm]
    simp [sign,Complex.I_mul_I]
  · exact map_one _

theorem step_empty : (step r X p * K) r r = K r r := by
  unfold step
  split
  · next h =>
      rw [add_mul,one_mul,smul_mul_assoc,mul_assoc (act true p.1),
        Matrix.add_apply,Matrix.smul_apply]
      have z : (act true p.1 * (act false p.2 * K)) r r = 0 :=
        (bit_filled r).left (true,p.1) (by simp [h.1]) _
      rw [z,smul_zero,add_zero]
  · rw [one_mul]

def gain (j i : Q) : ℂ := if r j = false ∧ r i = true then X j i else 0

theorem step_pair (i j : Q) :
    rawPair r (step r X p * K) j i =
      rawPair r K j i + if (j,i) = p then gain r X j i * K r r else 0 := by
  unfold step
  split
  · next h =>
      have e := hit r p.1 p.2 K h.1 h.2 i j
      rw [add_mul,one_mul,smul_mul_assoc]
      unfold rawPair at e ⊢
      rw [mul_add,mul_smul_comm,Matrix.add_apply,Matrix.smul_apply,e,smul_eq_mul]
      by_cases q : (j,i) = p
      · subst p; simp [gain,h]
      · have w : ¬(j = p.1 ∧ i = p.2) := fun t => q (Prod.ext t.1 t.2)
        simp [q,w]
  · next h =>
      by_cases q : (j,i) = p
      · subst p; simp [gain,h]
      · simp [q]

end ColumnTwist

#print axioms ColumnTwist.step_turn
#print axioms ColumnTwist.step_empty
#print axioms ColumnTwist.step_pair
