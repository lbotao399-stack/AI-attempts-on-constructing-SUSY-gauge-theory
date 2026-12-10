import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
namespace D06NovemberNativeGram133

/-- Actual square-factor tilt on a *rectangular* retained-column Dirac
factor. This proves the identity without replacing the principal Gram
by the square of a truncated Dirac matrix. -/
theorem rectangularTilt {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (D : Matrix ι κ ℝ) (M Minv : Matrix ι ι ℝ)
    (U Uinv : Matrix κ κ ℝ)
    (hM : Minv.transpose = Minv) (hU : U.transpose = U)
    (hMinv : Minv * M = 1) :
    (Minv * D * U).transpose * (M * D * Uinv) =
      U * (D.transpose * D) * Uinv := by
  calc
    _ = ((U * D.transpose) * Minv) * (M * D * Uinv) := by
      simp only [Matrix.transpose_mul, hM, hU, Matrix.mul_assoc]
    _ = (U * D.transpose) * (Minv * M) * D * Uinv := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hMinv, Matrix.mul_one]
      simp only [Matrix.mul_assoc]

/-- Ordered relative perturbation bound; it applies even for nonnormal
tilted brackets. The two linear terms plus the quadratic term retain
the Dirac gap rather than requiring a tilt on its square at g². -/
theorem relativePrice (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/8) :
    2*x+x^2 ≤ 1/2 := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]

/-- A finite-cutoff clouded positivity guard, from inverse lower form
and full symmetrized error, not just a small individual column. -/
theorem cloudPosFormExact (lo n b e : ℝ) (_hlo : 0 < lo) (_hn : 0 ≤ n)
    (hb : lo*n ≤ b) (he : |e| ≤ lo*n/2) : lo*n/2 ≤ b+e := by
  have h := (abs_le.mp he).1
  linarith

/-- A true right-inverse residual identity, no symmetry of the assembled
columns. -/
theorem assembledError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A G P : Matrix ι ι ℝ) (hg : G * A = 1) :
    P - G = G * (A * P - 1) := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hg, Matrix.one_mul, Matrix.mul_one]

#print axioms rectangularTilt
#print axioms relativePrice
#print axioms cloudPosFormExact
#print axioms assembledError
end D06NovemberNativeGram133
