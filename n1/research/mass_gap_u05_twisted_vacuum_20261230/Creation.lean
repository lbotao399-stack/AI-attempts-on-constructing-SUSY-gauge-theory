import TwistedVacuum.StringSign

/-! Explicit raising and lowering matrices, with their complete anticommutation identities. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def act (b : Bool) (i : Q) : Mat (State Q) :=
  fun r s => if r i = b then (if s = toggle i r then stringSign i r else 0) else 0

theorem act_mul (p : Bool) (i : Q) (M : Mat (State Q)) (r s : State Q) :
    (act p i * M) r s = if r i = p then stringSign i r * M (toggle i r) s else 0 := by
  by_cases h : r i = p <;>
    simp [act,Matrix.mul_apply,h,ite_mul,Finset.sum_ite_eq',zero_mul]

theorem act_same (p q : Bool) (i : Q) :
    act p i * act q i + act q i * act p i = if p ≠ q then 1 else 0 := by
  ext r s
  rw [Matrix.add_apply,act_mul,act_mul]
  cases p <;> cases q <;> cases h : r i <;>
    simp [act,toggle_twice,toggle_same,no_change,h,Matrix.one_apply,eq_comm,
      mul_ite,string_unit]

theorem act_other (p q : Bool) {i j : Q} (h : i ≠ j) :
    act p i * act q j + act q j * act p i = 0 := by
  ext r s
  rw [Matrix.add_apply,act_mul,act_mul]
  simp only [act,toggle_other h,toggle_other h.symm,toggle_commute h,
    Matrix.zero_apply]
  split_ifs <;> simp [exchange_sign h]

theorem act_star (p : Bool) (i : Q) : (act p i)ᴴ = act (!p) i := by
  ext r s
  have e : r = toggle i s ↔ s = toggle i r := by
    constructor <;> rintro rfl <;> rw [toggle_twice]
  by_cases h : s = toggle i r
  · subst s
    simp [act,string_real,toggle_twice,toggle_same,no_change,Bool.not_eq_eq_eq_not]
    split <;> simp [string_real]
  · simp [Matrix.conjTranspose_apply,act,mt e.mp h,h]

def bitFermions (r : State Q) : Fermions Q (Mat (State Q)) where
  creation := act true
  removal := act false
  vacuum := LinearMap.toContinuousLinearMap {
    toFun M := M r r
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

#print axioms TwistedVacuum.act
#print axioms TwistedVacuum.act_mul
#print axioms TwistedVacuum.act_same
#print axioms TwistedVacuum.act_other
#print axioms TwistedVacuum.act_star
#print axioms TwistedVacuum.bitFermions

end TwistedVacuum
end
