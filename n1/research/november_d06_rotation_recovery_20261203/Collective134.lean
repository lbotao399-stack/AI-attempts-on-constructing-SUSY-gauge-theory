import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace D06Collective134

/-- The angle margins follow analytically from the derivative of acos; here
we prove the exact finite consequence for every box-convolution offset. -/
theorem rampPlateaux (hi lo a b delta z : ℝ)
    (hhi : hi + 2 * delta ≤ a) (hlo : b + 2 * delta ≤ lo)
    (hz : |z| ≤ delta) :
    hi + z ≤ a ∧ b ≤ lo + z := by
  have hz0 : 0 ≤ delta := le_trans (abs_nonneg _) hz
  obtain ⟨h1,h2⟩ := abs_le.mp hz
  constructor <;> linarith

/-- The opposite-sign large-separation divided-difference guard. The
small separation branch uses the independent derivative estimate. -/
theorem oppositeSignGuard (x y u : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < u) (hxy : u ≤ x+y) :
    (1/(x+u) + 1/(y+u))/(x+y) ≤ 3/((x+u)*(y+u)) := by
  have ha : 0 < x+u := by linarith
  have hb : 0 < y+u := by linarith
  have hc : 0 < x+y := lt_of_lt_of_le hu hxy
  have hab : 0 < (x+u)*(y+u) := mul_pos ha hb
  apply (le_div_iff₀ hab).2
  calc
    _ = (x+y+2*u)/(x+y) := by
      field_simp; ring
    _ ≤ 3 := (div_le_iff₀ hc).2 (by linarith)

/-- The endpoint comparison argument has one common bounded test class;
finite maxima of two families with a uniform error differ by that error. -/
theorem boundedSupTransfer {ι : Type*} (f g : ι → ℝ)
    (p q : ι) (eps : ℝ) (hf : ∀ i, f i ≤ f p)
    (hg : ∀ i, g i ≤ g q) (h : ∀ i, |f i - g i| ≤ eps) :
    |f p - g q| ≤ eps := by
  rw [abs_le]
  obtain ⟨hp1,hp2⟩ := abs_le.mp (h p)
  obtain ⟨hq1,hq2⟩ := abs_le.mp (h q)
  constructor <;> linarith [hf q, hg p]

/-- Pointwise conditional maximization for the common test class;
the maximum at the actual conditional mean is proved by a square. -/
theorem posteriorSquare (m k : ℝ) :
    m*m - (2*m*k-k*k) = (m-k)^2 := by ring

#print axioms rampPlateaux
#print axioms oppositeSignGuard
#print axioms boundedSupTransfer
#print axioms posteriorSquare

end D06Collective134
