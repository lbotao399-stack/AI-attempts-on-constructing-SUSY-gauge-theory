import XuGap.OrientedMatch

/-!
# Symmetric dotted tensors and their normalized boosts

Use homogeneous coordinates so the point at infinity and the zero
tensor need no separate chart.
-/
noncomputable section
open scoped ComplexConjugate
namespace XuGap

def dottedMonomial (n : ℕ) (d : WeylPair) : SpinSlots 1 (n+1) :=
  fun k => (d 0)^(n-k.2.val)*(d 1)^k.2.val

theorem dottedPower_smul (n : ℕ) (d : WeylPair) (c : ℂ) :
    dottedMonomial n (c • d) = c^n • dottedMonomial n d := by
  ext k
  have h : n - k.2.val + k.2.val = n := Nat.sub_add_cancel (by omega)
  simp only [dottedMonomial,Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [mul_mul_mul_comm,← pow_add,h]

theorem dottedMonomial_line (n : ℕ) (z : ℂ) :
    dottedMonomial n (conj (spinLine z)) = extremal 1 (n+1) z := by
  ext k
  have h : k.1.val = 0 := by omega
  simp [extremal,dottedMonomial,spinLine,h]

theorem boostFactor_pow (E j : ℝ) (n : ℕ) :
    boostFactor E j ^ n = boostFactor E (n*j) := by
  induction n with
  | zero => simp [boostFactor]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,boostFactor_add]

theorem dottedPower_scaled {M : Module.End ℂ WeylPair} {u v : WeylPair} {E : ℝ}
    (n : ℕ) (h : boostFactor E (1/2) • M u = v) :
    dottedMonomial n (conj v) =
      boostFactor E (n/2) • dottedMonomial n (dottedMap M (conj u)) := by
  have e : conj v = boostFactor E (1/2) • dottedMap M (conj u) := by
    rw [← h]
    ext i
    simp [dottedMap,boostFactor_conj]
  rw [e,dottedPower_smul,boostFactor_pow,show (n:ℝ)*(1/2) = n/2 by ring]

#print axioms XuGap.dottedPower_smul
#print axioms XuGap.dottedMonomial_line
#print axioms XuGap.boostFactor_pow
#print axioms XuGap.dottedPower_scaled

end XuGap
