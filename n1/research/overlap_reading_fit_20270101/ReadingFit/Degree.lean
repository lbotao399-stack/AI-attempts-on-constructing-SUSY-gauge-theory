import ReadingFit.Order

/-! Four-dimensional divided derivatives and ordinary monomial tests. A Taylor term of positive order strictly lowers the degree. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

abbrev Multi := Fin 4 → ℕ
abbrev Spin := Fin 4
abbrev Atom := Multi × Spin × Fin 3

def mass (a : Multi) := ∑ μ, a μ

def degree (p : Atom) := mass p.1

def lowerIndex (p : Atom) (b : Multi) (i : Spin) : Atom :=
  (p.1 - b, i, p.2.2)

theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem mass_add (a b : Multi) : mass (a + b) = mass a + mass b := by
  simp [mass,Finset.sum_add_distrib]

theorem mass_pos {a : Multi} (h : a ≠ 0) : 0 < mass a := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
    (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem order_lt {p : Atom} {b : Multi} (h : b ≤ p.1) (e : b ≠ 0) (i : Spin) :
    degree (lowerIndex p b i) < degree p := by
  have k := mass_add (p.1-b) b
  rw [tsub_add_cancel_of_le h] at k
  change mass (p.1-b) < mass p.1
  have := mass_pos e
  omega

def monomial (a b : Multi) : ℂ :=
  (-Complex.I) ^ mass b * ∏ μ, ((a μ).descFactorial (b μ) : ℂ)

theorem monomial_zero (a : Multi) : monomial a 0 = 1 := by
  simp [monomial,mass_zero]

end ReadingFit

#print axioms ReadingFit.mass_zero
#print axioms ReadingFit.mass_add
#print axioms ReadingFit.mass_pos
#print axioms ReadingFit.order_lt
#print axioms ReadingFit.monomial_zero
