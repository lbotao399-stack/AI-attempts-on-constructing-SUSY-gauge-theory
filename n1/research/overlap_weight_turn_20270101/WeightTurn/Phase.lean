import WeightTurn.Block

/-! The loss of two units of doubled weight is the only wrong parity class modulo four. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

def exceptional (d m k : ℕ) : Prop :=
  6 ≤ m ∧ m + 2*k + 2 ≤ d ∧ (d - (m + 2*k)) % 4 = 2

instance (d m k : ℕ) : Decidable (exceptional d m k) := by
  unfold exceptional
  infer_instance

theorem signed_parity (n : ℕ) : (-1:ℂ)^n = if n % 2 = 0 then 1 else -1 := by
  conv_lhs => rw [← Nat.mod_add_div n 2,pow_add,pow_mul]
  have t : (-1:ℂ)^2 = 1 := by norm_num
  rw [t,one_pow,mul_one]
  split
  · next e => rw [e,pow_zero]
  · next e => rw [show n % 2 = 1 by omega,pow_one]

theorem same_parity {d m : ℕ} {P : Raw} (ne : P ≠ 0)
    (e : (-1:ℂ)^d • P = (-1:ℂ)^m • P) : d % 2 = m % 2 := by
  have g := smul_left_injective ℂ ne e
  rw [signed_parity,signed_parity] at g
  split_ifs at g <;> first | omega | norm_num at g

theorem phase_ratio {m d k : ℕ} (h : 6 ≤ m) (b : m + 2*k ≤ d)
    (e : d % 2 = m % 2) :
    Complex.I^(m + 2*k) =
      Complex.I^d * (if exceptional d m k then -1 else 1) := by
  let u := (d - (m + 2*k)) / 2
  have a : d = (m + 2*k) + 2*u := by unfold u;omega
  have r : exceptional d m k ↔ u % 2 ≠ 0 := by unfold exceptional u;omega
  conv_rhs => lhs; rw [a,pow_add,pow_mul,Complex.I_sq,signed_parity]
  rw [if_congr r rfl rfl]
  split_ifs <;> simp_all

end WeightTurn

#print axioms WeightTurn.signed_parity
#print axioms WeightTurn.same_parity
#print axioms WeightTurn.phase_ratio
