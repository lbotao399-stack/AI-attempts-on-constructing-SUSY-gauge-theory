import Recon.Stmt.Poincare

/-! # The decomposition `aa r * rr φ * aa s = rr α * aa q * rr β` with differentiable `α`, `q`, `β` -/

noncomputable section

open Complex Matrix GoT LatticeDag LatticeDag.FieldNodes

namespace Recon.Rank

/-- Polar coordinates in the right half plane. -/
theorem polar {x : ℝ} (y : ℝ) (hx : 0 < x) :
    √(x ^ 2 + y ^ 2) * Real.cos (Real.arctan (y / x)) = x ∧ √(x ^ 2 + y ^ 2) * Real.sin (Real.arctan (y / x)) = y := by
  have hN : 0 < √(x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have e : √(1 + (y / x) ^ 2) = √(x ^ 2 + y ^ 2) / x := by
    have : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  rw [Real.cos_arctan, Real.sin_arctan, e]
  constructor <;> field_simp

/-- The matrix identity from its real entries. -/
theorem entries {r φ s α q β : ℝ}
    (h00 : Real.exp (r / 2) * Real.cos (φ / 2) * Real.exp (s / 2) =
      Real.cos (α / 2) * Real.exp (q / 2) * Real.cos (β / 2) - Real.sin (α / 2) * Real.exp (-(q / 2)) * Real.sin (β / 2))
    (h01 : Real.exp (r / 2) * Real.sin (φ / 2) * Real.exp (-(s / 2)) =
      Real.cos (α / 2) * Real.exp (q / 2) * Real.sin (β / 2) + Real.sin (α / 2) * Real.exp (-(q / 2)) * Real.cos (β / 2))
    (h10 : Real.exp (-(r / 2)) * Real.sin (φ / 2) * Real.exp (s / 2) =
      Real.sin (α / 2) * Real.exp (q / 2) * Real.cos (β / 2) + Real.cos (α / 2) * Real.exp (-(q / 2)) * Real.sin (β / 2))
    (h11 : Real.exp (-(r / 2)) * Real.cos (φ / 2) * Real.exp (-(s / 2)) =
      Real.cos (α / 2) * Real.exp (-(q / 2)) * Real.cos (β / 2) - Real.sin (α / 2) * Real.exp (q / 2) * Real.sin (β / 2)) :
    aa r * rr φ * aa s = rr α * aa q * rr β := by
  replace h00 := congrArg Complex.ofReal h00
  replace h01 := congrArg Complex.ofReal h01
  replace h10 := congrArg Complex.ofReal h10
  replace h11 := congrArg Complex.ofReal h11
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub] at h00 h01 h10 h11
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aa, rr, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_exp]
  · linear_combination h00
  · linear_combination -h01
  · linear_combination h10
  · linear_combination h11

theorem path (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : ∃ α q β : ℝ → ℝ, α 0 = 0 ∧ q 0 = r + s ∧ β 0 = 0 ∧ ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
    0 ≤ q φ ∧ DifferentiableAt ℝ α φ ∧ DifferentiableAt ℝ q φ ∧ DifferentiableAt ℝ β φ ∧
    aa r * rr φ * aa s = rr (α φ) * aa (q φ) * rr (β φ) := by
  obtain ⟨a, ha⟩ : ∃ a, a = (r + s) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (r - s) / 2 := ⟨_, rfl⟩
  have a0 : 0 < Real.sinh a := Real.sinh_pos_iff.mpr (by linarith)
  have a1 := Real.cosh_pos a
  let A : ℝ → ℝ := fun φ => Real.arctan (Real.sin (φ / 2) * Real.cosh b / (Real.cos (φ / 2) * Real.cosh a))
  let D : ℝ → ℝ := fun φ => Real.arctan (-(Real.sin (φ / 2) * Real.sinh b) / (Real.cos (φ / 2) * Real.sinh a))
  let P : ℝ → ℝ := fun φ => (Real.cos (φ / 2) * Real.sinh a) ^ 2 + (-(Real.sin (φ / 2) * Real.sinh b)) ^ 2
  let Q : ℝ → ℝ := fun φ => Real.arsinh √(P φ)
  have A0 : A 0 = 0 := by simp [A]
  have D0 : D 0 = 0 := by simp [D]
  have Q0 : Q 0 = a := by simp [Q, P, Real.sqrt_sq a0.le, Real.arsinh_sinh]
  refine ⟨fun φ => A φ + D φ, fun φ => 2 * Q φ, fun φ => A φ - D φ, by simp [A0, D0], by simp only [Q0]; linarith, by simp [A0, D0], fun φ hφ => ?_⟩
  have c0 : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have dc : DifferentiableAt ℝ (fun φ : ℝ => Real.cos (φ / 2)) φ := by fun_prop
  have ds : DifferentiableAt ℝ (fun φ : ℝ => Real.sin (φ / 2)) φ := by fun_prop
  have dA : DifferentiableAt ℝ A φ := ((ds.mul_const _).div (dc.mul_const _) (mul_pos c0 a1).ne').arctan
  have dD : DifferentiableAt ℝ D φ := ((ds.mul_const _).neg.div (dc.mul_const _) (mul_pos c0 a0).ne').arctan
  have P0 : 0 < P φ := add_pos_of_pos_of_nonneg (pow_pos (mul_pos c0 a0) 2) (sq_nonneg _)
  have dP : DifferentiableAt ℝ P φ := ((dc.mul_const _).pow 2).add ((ds.mul_const _).neg.pow 2)
  have dQ : DifferentiableAt ℝ Q φ := (dP.sqrt P0.ne').arsinh
  refine ⟨mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)), dA.add dD, dQ.const_mul 2, dA.sub dD, ?_⟩
  obtain ⟨p1, p2⟩ := polar (-(Real.sin (φ / 2) * Real.sinh b)) (mul_pos c0 a0)
  obtain ⟨p3, p4⟩ := polar (Real.sin (φ / 2) * Real.cosh b) (mul_pos c0 a1)
  have q1 : Real.sinh (Q φ) = √(P φ) := Real.sinh_arsinh _
  have q2 : Real.cosh (Q φ) = √((Real.cos (φ / 2) * Real.cosh a) ^ 2 + (Real.sin (φ / 2) * Real.cosh b) ^ 2) := by
    rw [Real.cosh_arsinh, Real.sq_sqrt P0.le]
    congr 1
    simp only [P, mul_pow, neg_sq, Real.cosh_sq]
    linear_combination -Real.cos_sq_add_sin_sq (φ / 2)
  change √(P φ) * Real.cos (D φ) = _ at p1
  change √(P φ) * Real.sin (D φ) = _ at p2
  change _ * Real.cos (A φ) = _ at p3
  change _ * Real.sin (A φ) = _ at p4
  rw [← q1] at p1 p2
  rw [← q2] at p3 p4
  have e1 : A φ = (A φ + D φ) / 2 + (A φ - D φ) / 2 := by ring
  have e2 : D φ = (A φ + D φ) / 2 - (A φ - D φ) / 2 := by ring
  rw [e2, Real.cos_sub] at p1
  rw [e2, Real.sin_sub] at p2
  rw [e1, Real.cos_add] at p3
  rw [e1, Real.sin_add] at p4
  have x1 : Real.exp (r / 2) * Real.exp (s / 2) = Real.cosh a + Real.sinh a := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]; congr 1; linarith
  have x2 : Real.exp (r / 2) * Real.exp (-(s / 2)) = Real.cosh b + Real.sinh b := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]; congr 1; linarith
  have x3 : Real.exp (-(r / 2)) * Real.exp (s / 2) = Real.cosh b - Real.sinh b := by
    rw [Real.cosh_sub_sinh, ← Real.exp_add]; congr 1; linarith
  have x4 : Real.exp (-(r / 2)) * Real.exp (-(s / 2)) = Real.cosh a - Real.sinh a := by
    rw [Real.cosh_sub_sinh, ← Real.exp_add]; congr 1; linarith
  have y1 : Real.exp (2 * Q φ / 2) = Real.cosh (Q φ) + Real.sinh (Q φ) := by rw [Real.cosh_add_sinh]; congr 1; ring
  have y2 : Real.exp (-(2 * Q φ / 2)) = Real.cosh (Q φ) - Real.sinh (Q φ) := by rw [Real.cosh_sub_sinh]; congr 1; ring
  refine entries ?_ ?_ ?_ ?_ <;> simp only [y1, y2]
  · linear_combination Real.cos (φ / 2) * x1 - p3 - p1
  · linear_combination Real.sin (φ / 2) * x2 - p4 + p2
  · linear_combination Real.sin (φ / 2) * x3 - p4 - p2
  · linear_combination Real.cos (φ / 2) * x4 - p3 + p1

end Recon.Rank
