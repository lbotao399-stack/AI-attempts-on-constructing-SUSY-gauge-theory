import TwistedVacuum.Bits

/-! Changing one bit changes exactly one sign in the earlier Jordan-Wigner string. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem string_unit (i : Q) (r : State Q) : stringSign i r * stringSign i r = 1 := by
  rw [stringSign,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  unfold factors
  split <;> simp [sign_inv]

omit [DecidableEq Q] in
theorem string_real (i : Q) (r : State Q) : conj (stringSign i r) = stringSign i r := by
  simp only [stringSign,map_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  unfold factors signBit
  split_ifs <;> simp

theorem toggle_string (i j : Q) (r : State Q) :
    stringSign i (toggle j r) = if label j < label i then -stringSign i r else stringSign i r := by
  unfold stringSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (factors i r) (Finset.mem_univ j)]
  have eq : (∏ k ∈ Finset.univ.erase j, factors i (toggle j r) k) =
      ∏ k ∈ Finset.univ.erase j, factors i r k := by
    refine Finset.prod_congr rfl ?_
    intro k hk
    rw [factors,factors,toggle_other (Finset.mem_erase.mp hk).1]
  rw [eq,factors,factors,toggle_same,sign_flip]
  split <;> simp

theorem no_change (i : Q) (r : State Q) : stringSign i (toggle i r) = stringSign i r := by
  simp [toggle_string]

theorem exchange_sign {i j : Q} (h : i ≠ j) (r : State Q) :
    stringSign i r * stringSign j (toggle i r) =
      -(stringSign j r * stringSign i (toggle j r)) := by
  have e : label i ≠ label j := fun s => h (label_inj s)
  rcases lt_or_gt_of_ne e with a|a <;>
    simp [toggle_string,a,not_lt.mpr a.le,mul_comm]

#print axioms TwistedVacuum.string_unit
#print axioms TwistedVacuum.string_real
#print axioms TwistedVacuum.toggle_string
#print axioms TwistedVacuum.no_change
#print axioms TwistedVacuum.exchange_sign

end TwistedVacuum
end
