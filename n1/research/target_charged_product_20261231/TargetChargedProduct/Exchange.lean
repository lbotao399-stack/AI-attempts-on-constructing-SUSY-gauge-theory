import TargetChargedProduct.Weights

/-! Both eigenvalues of the signed mass block are needed for invertibility. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

/-- The matrix in the oriented charge basis. -/
def exchange (x y : ℝ) : Plane :=
  !![(x:ℂ), (y:ℂ); (y:ℂ), (x:ℂ)]

theorem det_exchange (x y : ℝ) :
    (exchange x y).det = (((x+y) * (x-y) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  change (x:ℂ) * x - y * y = _
  push_cast
  ring

theorem exchange_regular {x y : ℝ} (hp : 3/4 ≤ x+y) (hm : 3/4 ≤ x-y) :
    (exchange x y).det ≠ 0 := by
  rw [det_exchange]
  exact Complex.ofReal_ne_zero.mpr (mul_pos (by linarith) (by linarith)).ne'

theorem raw_regular {r h : ℕ → ℝ} {M : ℕ → Plane}
    (regular : ∀ i, (converted r h M i).det ≠ 0) (i : ℕ) : (M i).det ≠ 0 := by
  intro e
  exact regular i (by rw [converted,Matrix.det_smul,e,mul_zero])

end
end TargetReconstruction.ShortTest.Charged
