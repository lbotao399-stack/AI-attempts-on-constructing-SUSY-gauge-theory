import TargetThinPolynomials.Shell

/-! A summable majorant at the first integral power above dimension four. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
def coverWeight (a : ℝ) (n : ℕ) : ℝ := a^4 / (1+a*n)^5

theorem coverWeight_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 ≤ coverWeight a n := by
  unfold coverWeight
  positivity

theorem step_coverWeight {a : ℝ} (ha : 0 < a) (n : ℕ) :
    80 * ((n:ℝ)+1)^3 * coverWeight a (n+1) ≤
      80 * (1 / (1+a*n) - 1 / (1+a*((n:ℝ)+1))) := by
  have h : 0 < 1 + a * ((n:ℝ)+1) := by positivity
  have h' : 0 < 1 + a * n := by positivity
  have h1 : (a*((n:ℝ)+1))^3 ≤ (1+a*(n+1:ℝ))^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : 1+a*n ≤ 1+a*((n:ℝ)+1) := by linarith
  unfold coverWeight
  rw [Nat.cast_succ]
  calc
    _ = 80 * (a / (1+a*((n:ℝ)+1))^2) *
        ((a*((n:ℝ)+1))^3 / (1+a*((n:ℝ)+1))^3) := by field_simp
    _ ≤ 80 * (a / (1+a*((n:ℝ)+1))^2) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr h1) (by positivity)
    _ ≤ 80 * (a / ((1+a*n)*(1+a*((n:ℝ)+1)))) := by
      rw [mul_one, sq]
      gcongr
    _ = _ := by field_simp; ring

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.coverWeight
#print axioms TargetThinPolynomials.coverWeight_nonneg
#print axioms TargetThinPolynomials.step_coverWeight
