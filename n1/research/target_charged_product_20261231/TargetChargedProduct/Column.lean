import TargetChargedProduct.Weights

/-! The inverse column in reverse order and the exact terminal readout. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

/-- Inverses are multiplied on the left as the upper level increases. -/
def backward (M : ℕ → Plane) (q : ℕ) : Plane :=
  ((List.range' 0 q).reverse.map (fun i => (M i)⁻¹)).prod

theorem inverse_steps (M : ℕ → Plane) (q : ℕ) :
    backward M q = (steps M 0 q)⁻¹ := by
  induction q with
  | zero =>
    have e : (1 : Plane)⁻¹ = 1 := by
      simpa only [mul_one] using Matrix.nonsing_inv_mul (1 : Plane) (by simp)
    simp [backward,empty,e]
  | succ q ih =>
    rw [extend M (Nat.zero_le _),Matrix.mul_inv_rev,← ih]
    simp [backward,List.range'_concat]

def column (r : ℕ → ℝ) (M : ℕ → Plane) (q : ℕ) : Plane :=
  ((((r 0 / r q)^4 : ℝ) : ℂ)⁻¹) • backward M q

def reading (r : ℕ → ℝ) (M E : ℕ → Plane) (q : ℕ) : Plane :=
  (((r 0 : ℂ)^4)⁻¹) • ((column r M q)⁻¹ * E q)

def terminal (h : ℕ → ℝ) (E : ℕ → Plane) (q : ℕ) : Plane :=
  (((h q : ℂ)^2)⁻¹) • E q

def reference (r h : ℕ → ℝ) : ℂ := (h 0 : ℂ)^2 / (r 0 : ℂ)^3

end
end TargetReconstruction.ShortTest.Charged
