import LapClaim

/-!
# Every rational interior point lies on all sufficiently fine factorial meshes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem contains (x : ℚ) (s : |(x : ℝ)| < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ k ≤ 2 * n.factorial ∧
      ((x:ℝ)+1)*(n.factorial:ℝ) = (k:ℝ) := by
  let y := x+1
  have i : 0 < (y:ℝ) ∧ (y:ℝ) ≤ 2 := by
    have j := abs_lt.mp s
    simp only [y,Rat.cast_add,Rat.cast_one]
    constructor <;> linarith
  have a : 0 < y.num := Rat.num_pos.mpr (by exact_mod_cast i.1)
  filter_upwards [eventually_ge_atTop y.den] with n h
  obtain ⟨m,e⟩ := Nat.dvd_factorial y.den_pos h
  let k := y.num.natAbs * m
  have l : (y:ℝ)*(n.factorial:ℝ) = (k:ℝ) := by
    have t : (y.num.natAbs:ℝ) = (y.num:ℝ) := by
      rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast a.le)]
    have u : (0:ℝ) < y.den := by exact_mod_cast y.den_pos
    rw [e,Nat.cast_mul,Rat.cast_def,← mul_assoc,div_mul_cancel₀ _ u.ne']
    simp only [k,Nat.cast_mul,t]
  have m' : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨k,?_,?_,?_⟩
  · have b := l ▸ mul_pos i.1 m'
    exact_mod_cast b
  · have b : (k:ℝ) ≤ 2 * n.factorial := l ▸ mul_le_mul_of_nonneg_right i.2 m'.le
    exact_mod_cast b
  · simpa [y] using l

#print axioms LocalHankel.contains
end LocalHankel
