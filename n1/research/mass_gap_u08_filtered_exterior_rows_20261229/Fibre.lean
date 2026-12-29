import ExteriorRead.Example

/-! A single fixed preweight for all masses at a given cutoff.
The vacuum generating function, odd and even source budgets and
off-diagonal word can be computed without a singular denominator. -/

namespace ExteriorRead

noncomputable def denom (w y : ℝ) := (w^2+y^2)*(4*w^2+y^2)
noncomputable def charged (w y : ℝ) := y/(w^2+y^2) + y/(4*w^2+y^2)
noncomputable def mixed (w y : ℝ) := w/(w^2+y^2) + 2*w/(4*w^2+y^2)
noncomputable def weight (w y : ℝ) := denom w y / (4*w^2)
noncomputable def partition (w y : ℝ) := 1-w^2 + weight w y
noncomputable def cell (w y : ℝ) :=
  six (y/(w^2+y^2)) (y/(4*w^2+y^2)) (w/(w^2+y^2)) (2*w/(4*w^2+y^2))

theorem vacuum_identity {w : ℝ} (hw : 0 < w) (y : ℝ) :
    partition w y = 1 + 5*y^2/4 + y^4/(4*w^2) := by
  unfold partition weight denom
  field_simp
  ring

theorem response_odd {w : ℝ} (hw : 0 < w) (y : ℝ) :
    weight w y * (2*charged w y) = 5*y/2 + y^3/w^2 := by
  unfold weight denom charged
  have h : 0 < w^2+y^2 := by positivity
  have h' : 0 < 4*w^2+y^2 := by positivity
  field_simp
  ring

theorem response_even {w : ℝ} (hw : 0 < w) (y : ℝ) :
    weight w y * (charged w y ^ 2 + mixed w y ^ 2) = 9/4+y^2/w^2 := by
  unfold weight denom charged mixed
  have h : 0 < w^2+y^2 := by positivity
  have h' : 0 < 4*w^2+y^2 := by positivity
  field_simp
  ring

theorem response_cell {w : ℝ} (hw : 0 < w) (y : ℝ) :
    weight w y * cell w y = 3/(4*w) := by
  unfold weight denom cell
  rw [six_expansion]
  have h : 0 < w^2+y^2 := by positivity
  have h' : 0 < 4*w^2+y^2 := by positivity
  field_simp
  ring

theorem partition_price {w y : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ w) :
    1 ≤ partition w y ∧ partition w y ≤ 3 := by
  rw [vacuum_identity hw]
  have h₁ : y^2 ≤ w^2 := pow_le_pow_left₀ hy hy' 2
  have h₂ : w^2 ≤ 1 := pow_le_one₀ hw.le hw'
  have h₃ : y^4/(4*w^2) ≤ y^2/4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg y)]
  constructor
  · have ht : 0 ≤ y^4/(4*w^2) := by positivity
    nlinarith [sq_nonneg y]
  · linarith

theorem fixed_preweight {w y : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ w) :
    weight w y * (2*charged w y) / partition w y ≤ 4*y ∧
    weight w y * (charged w y^2 + mixed w y^2) / partition w y ≤ 4 ∧
    1/(4*w) ≤ weight w y * cell w y / partition w y := by
  obtain ⟨h₁,h₂⟩ := partition_price hw hw' hy hy'
  have hp : 0 < partition w y := by linarith
  have hs := pow_le_pow_left₀ hy hy' 2
  rw [response_odd hw, response_even hw, response_cell hw]
  refine ⟨?_, ?_, ?_⟩
  · have h : y^3/w^2 ≤ y := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hs hy]
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h₁ hy]
  · have h : y^2/w^2 ≤ 1 := (div_le_one (by positivity)).mpr hs
    rw [div_le_iff₀ hp]
    linarith
  · rw [le_div_iff₀ hp, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right h₂ (by positivity)

end ExteriorRead

#print axioms ExteriorRead.denom
#print axioms ExteriorRead.charged
#print axioms ExteriorRead.mixed
#print axioms ExteriorRead.weight
#print axioms ExteriorRead.partition
#print axioms ExteriorRead.cell
#print axioms ExteriorRead.vacuum_identity
#print axioms ExteriorRead.response_odd
#print axioms ExteriorRead.response_even
#print axioms ExteriorRead.response_cell
#print axioms ExteriorRead.partition_price
#print axioms ExteriorRead.fixed_preweight
