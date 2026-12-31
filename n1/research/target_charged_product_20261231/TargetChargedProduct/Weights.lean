import TargetChargedProduct.Steps

/-! Telescoping of the level lengths and two gluino weights. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

def ratio (r h : ℕ → ℝ) (i q : ℕ) : ℝ :=
  (r i / r q)^3 * (h q / h i)^2

def converted (r h : ℕ → ℝ) (M : ℕ → Plane) (i : ℕ) : Plane :=
  (ratio r h i (i+1) : ℂ) • M i

variable {r h : ℕ → ℝ}

theorem ratio_ne (hr : ∀ i, 0 < r i) (hh : ∀ i, 0 < h i) (i q : ℕ) :
    ratio r h i q ≠ 0 := by
  unfold ratio
  have := hr i
  have := hr q
  have := hh i
  have := hh q
  positivity

theorem telescope (hr : ∀ i, 0 < r i) (hh : ∀ i, 0 < h i) (M : ℕ → Plane)
    {i q : ℕ} (b : i ≤ q) :
    steps (converted r h M) i q = (ratio r h i q : ℂ) • steps M i q := by
  induction q, b using Nat.le_induction with
  | base => simp [empty,ratio,(hr i).ne',(hh i).ne']
  | succ q b ih =>
    have e : ratio r h i q * ratio r h q (q+1) = ratio r h i (q+1) := by
      unfold ratio
      have := (hr q).ne'
      have := (hh q).ne'
      field_simp
    rw [extend _ b,extend M b,ih,converted,smul_mul_assoc,mul_smul_comm,smul_smul,
      ← Complex.ofReal_mul,e]

end
end TargetReconstruction.ShortTest.Charged
