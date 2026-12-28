import Mathlib

/-!
Finite real-coordinate algebra for the two quaternionic columns of the magnetic
four-zero-mode Gram matrix. No measure, lattice, or continuum construction
assertion. Compiled by root on Lean 4.19 / pinned Mathlib with trust 0 before the axiom audit commands were appended.
-/

namespace XuGap.MagneticPair947

/-- Lagrange's identity in four real coordinates, implemented by six squares. -/
theorem dot_sq_le_mul_normSq
    (x1 x2 x3 x4 y1 y2 y3 y4 : ℝ) :
    (x1*y1 + x2*y2 + x3*y3 + x4*y4)^2 ≤
      (x1^2 + x2^2 + x3^2 + x4^2) *
      (y1^2 + y2^2 + y3^2 + y4^2) := by
  have h :
      0 ≤ (x1*y2-x2*y1)^2 + (x1*y3-x3*y1)^2 +
          (x1*y4-x4*y1)^2 + (x2*y3-x3*y2)^2 +
          (x2*y4-x4*y2)^2 + (x3*y4-x4*y3)^2 := by
    positivity
  calc
    (x1*y1 + x2*y2 + x3*y3 + x4*y4)^2
      ≤ (x1*y1 + x2*y2 + x3*y3 + x4*y4)^2 +
          ((x1*y2-x2*y1)^2 + (x1*y3-x3*y1)^2 +
          (x1*y4-x4*y1)^2 + (x2*y3-x3*y2)^2 +
          (x2*y4-x4*y2)^2 + (x3*y4-x4*y3)^2) := by linarith
    _ = (x1^2+x2^2+x3^2+x4^2)*(y1^2+y2^2+y3^2+y4^2) := by ring

/-- Positive paired Gram matrices have nonnegative mixed determinant.
Here a,b and c,d are the real diagonal entries of the two quaternionic
Hermitian matrices, and x,y are the real coordinates of their respective
off-diagonal entries. The two hypotheses hx,hy are the PSD constraints. -/
theorem paired_mixed_det_nonneg
    (a b c d x1 x2 x3 x4 y1 y2 y3 y4 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x1^2 + x2^2 + x3^2 + x4^2 ≤ a*b)
    (hy : y1^2 + y2^2 + y3^2 + y4^2 ≤ c*d) :
    0 ≤ a*d + b*c - 2*(x1*y1 + x2*y2 + x3*y3 + x4*y4) := by
  let u : ℝ := x1*y1 + x2*y2 + x3*y3 + x4*y4
  have hy0 : 0 ≤ y1^2 + y2^2 + y3^2 + y4^2 := by positivity
  have hab0 : 0 ≤ a*b := mul_nonneg ha hb
  have hdot : u^2 ≤ (a*b)*(c*d) := by
    dsimp [u]
    exact le_trans (dot_sq_le_mul_normSq x1 x2 x3 x4 y1 y2 y3 y4)
      (mul_le_mul hx hy hy0 hab0)
  have hR : 0 ≤ a*d + b*c := add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc)
  have hAM : 4*((a*b)*(c*d)) ≤ (a*d+b*c)^2 := by
    have hh : 0 ≤ (a*d-b*c)^2 := sq_nonneg _
    nlinarith only [hh]
  have hd2 : (2*u)^2 ≤ (a*d+b*c)^2 := by nlinarith only [hdot,hAM]
  change 0 ≤ a*d+b*c-2*u
  by_contra! h
  have h1 : 0 < 2*u-(a*d+b*c) := by linarith
  have h2 : 0 < 2*u+(a*d+b*c) := by linarith only [h1,hR]
  have hh := mul_pos h1 h2
  nlinarith only [hh,hd2]

/-- Algebraic analogue of the integrated mixed determinant: if the two
quaternionic columns are orthonormal in the original normalized spatial
measure, the aggregate diagonal entries integrate to 1 and the four
off-diagonal real coordinates integrate to 0. -/
theorem paired_mixed_det_total
    (a b x1 x2 x3 x4 : ℝ)
    (ha : a = 1) (hb : b = 1)
    (hx1 : x1 = 0) (hx2 : x2 = 0) (hx3 : x3 = 0) (hx4 : x4 = 0) :
    a*b + b*a - 2*(x1*x1 + x2*x2 + x3*x3 + x4*x4) = 2 := by
  rw [ha,hb,hx1,hx2,hx3,hx4]
  norm_num

end XuGap.MagneticPair947

/- Explicit kernel dependency audit. -/
#print axioms XuGap.MagneticPair947.dot_sq_le_mul_normSq
#print axioms XuGap.MagneticPair947.paired_mixed_det_nonneg
#print axioms XuGap.MagneticPair947.paired_mixed_det_total
