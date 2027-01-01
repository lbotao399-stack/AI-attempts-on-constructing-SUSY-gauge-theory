import TargetWardExponential.Algebra

/-! The exponential uses the full number of slots as a finite upper limit. At a given subword the unused terms vanish. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
def invFac (n : ℕ) : ℂ := (n.factorial:ℂ)⁻¹

theorem step_fac (n : ℕ) : invFac (n+1) * (n+1:ℂ) = invFac n := by
  rw [invFac,invFac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (by norm_cast),mul_one]

def poly (F : Table J) : ℕ → Table J
  | 0 => unitTable
  | n+1 => poly F n + invFac (n+1) • power p F (n+1)

theorem poly_one (F : Table J) : poly p F 1 = unitTable + F := by
  simp [poly,invFac,power,conv_unit]

theorem poly_even {F : Table J} (h : Pure p F) (n : ℕ) : Pure p (poly p F n) := by
  induction n with
  | zero => exact unit_even p
  | succ n ih => exact even_sum p ih (even_scale p (even_power p h _) _)

theorem poly_above (F : Table J) (z : F ∅ = 0) {m n : ℕ} (q : m ≤ n)
    (s : Finset J) (h : s.card ≤ m) : poly p F n s = poly p F m s := by
  induction n, q using Nat.le_induction with
  | base => rfl
  | succ n q ih =>
    rw [poly,Pi.add_apply,Pi.smul_apply,power_zeros p F z _ _ (by omega),
      smul_zero,add_zero,ih]

def expTable [Fintype J] (F : Table J) : Table J := poly p F (Fintype.card J)

theorem exp_even [Fintype J] {F : Table J} (h : Pure p F) :
    Pure p (expTable p F) := poly_even p h _

theorem exp_one [Fintype J] {F : Table J} (z : F ∅ = 0) : expTable p F ∅ = 1 := by
  rw [expTable,poly_above p F z (Nat.zero_le _) _ (by simp),poly,unitTable,if_pos rfl]

end
end TargetWardExponential

#print axioms TargetWardExponential.invFac
#print axioms TargetWardExponential.step_fac
#print axioms TargetWardExponential.poly
#print axioms TargetWardExponential.poly_one
#print axioms TargetWardExponential.poly_even
#print axioms TargetWardExponential.poly_above
#print axioms TargetWardExponential.expTable
#print axioms TargetWardExponential.exp_even
#print axioms TargetWardExponential.exp_one
