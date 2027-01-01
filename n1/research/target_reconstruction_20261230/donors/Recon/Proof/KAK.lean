import Recon.Stmt.Poincare

/-! # The node `KAK`: the decomposition `A = u a u'` in `SL(2, ℂ)`

An eigenvector `(x, y)` of `Aᴴ A` and the vector `(-ȳ, x̄)` have orthogonal images under `A`. The product of the lengths of the images is one. -/

noncomputable section

open scoped ComplexConjugate

open Complex Matrix GoT LatticeGap

namespace Recon.Kak

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The element of `SU(2)` with first column `(p, q)`. -/
def su (p q : ℂ) (h : conj p * p + conj q * q = 1) : SL2 := ⟨!![p, -conj q; q, conj p], by rw [Matrix.det_fin_two_of]; linear_combination h⟩

theorem su_unitary (p q : ℂ) (h : conj p * p + conj q * q = 1) : (su p q h).1 ∈ unitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    first | ring1 | linear_combination h

theorem conj_sq (v : ℂ) : conj v * v = (normSq v : ℂ) := by rw [mul_comm, Complex.mul_conj]

/-- The decomposition from a unit vector `(x, y)` such that `A (x, y)` and `A (-ȳ, x̄)` are orthogonal and the first is not shorter than one. -/
theorem core (A : SL2) (x y : ℂ) (hn : conj x * x + conj y * y = 1)
    (ho : conj (A.1 0 0 * x + A.1 0 1 * y) * (A.1 0 1 * conj x - A.1 0 0 * conj y)
      + conj (A.1 1 0 * x + A.1 1 1 * y) * (A.1 1 1 * conj x - A.1 1 0 * conj y) = 0)
    (hl : 1 ≤ normSq (A.1 0 0 * x + A.1 0 1 * y) + normSq (A.1 1 0 * x + A.1 1 1 * y)) :
    ∃ (u u' : SL2) (q : ℝ), u.1 ∈ unitaryGroup (Fin 2) ℂ ∧ u'.1 ∈ unitaryGroup (Fin 2) ℂ ∧ 0 ≤ q ∧ A = u * aa q * u' := by
  have hd : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.2
  generalize ea : A.1 0 0 = a at *
  generalize eb : A.1 0 1 = b at *
  generalize ec : A.1 1 0 = c at *
  generalize ed : A.1 1 1 = d at *
  obtain ⟨v1, h1⟩ : ∃ v, v = a * x + b * y := ⟨_, rfl⟩
  obtain ⟨v2, h2⟩ : ∃ v, v = c * x + d * y := ⟨_, rfl⟩
  rw [← h1, ← h2] at ho hl
  set l : ℝ := normSq v1 + normSq v2 with hL
  have l0 : 0 < l := by linarith
  set n : ℝ := Real.sqrt l with hN
  have n0 : 0 < n := Real.sqrt_pos.mpr l0
  have nn : n * n = l := Real.mul_self_sqrt l0.le
  have n1 : 1 ≤ n := by rw [hN]; exact Real.one_le_sqrt.mpr hl
  have nc : (n : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have nv : (n : ℂ) * n = conj v1 * v1 + conj v2 * v2 := by rw [conj_sq, conj_sq]; exact_mod_cast nn
  have dt : v1 * (d * conj x - c * conj y) - v2 * (b * conj x - a * conj y) = 1 := by
    rw [h1, h2]; linear_combination (conj x * x + conj y * y) * hd + hn
  have w1 : (n : ℂ) * n * (b * conj x - a * conj y) = -conj v2 := by
    rw [nv]; linear_combination v1 * ho - conj v2 * dt
  have w2 : (n : ℂ) * n * (d * conj x - c * conj y) = conj v1 := by
    rw [nv]; linear_combination v2 * ho + conj v1 * dt
  have hu : conj (v1 / n) * (v1 / n) + conj (v2 / n) * (v2 / n) = 1 := by
    rw [map_div₀, map_div₀, Complex.conj_ofReal]; field_simp; rw [sq, nv]
  have hu' : conj (conj x) * conj x + conj (-y) * -y = 1 := by simp only [Complex.conj_conj, map_neg]; linear_combination hn
  have e1 : Real.exp (2 * Real.log n / 2) = n := by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log n0]
  have e2 : Real.exp (-(2 * Real.log n / 2)) = n⁻¹ := by rw [Real.exp_neg, e1]
  refine ⟨su _ _ hu, su _ _ hu', 2 * Real.log n, su_unitary _ _ _, su_unitary _ _ _, by have := Real.log_nonneg n1; positivity, ?_⟩
  have p1 : v1 / n * n = v1 := div_mul_cancel₀ _ nc
  have p2 : v2 / n * n = v2 := div_mul_cancel₀ _ nc
  have q1 : -conj (v2 / n) * (n : ℂ)⁻¹ = b * conj x - a * conj y := by
    rw [map_div₀, Complex.conj_ofReal]; field_simp; linear_combination -w1
  have q2 : conj (v1 / n) * (n : ℂ)⁻¹ = d * conj x - c * conj y := by
    rw [map_div₀, Complex.conj_ofReal]; field_simp; linear_combination -w2
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [su, aa, e1, e2, Complex.ofReal_inv, Matrix.mul_fin_two, mul_zero, add_zero, zero_add, p1, p2, q1, q2, map_neg,
    Complex.conj_conj, neg_neg]
  rw [Matrix.eta_fin_two A.1, ea, eb, ec, ed, h1, h2]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -a * hn
  · linear_combination -b * hn
  · linear_combination -c * hn
  · linear_combination -d * hn

/-- A unit eigenvector of `Aᴴ A`. -/
theorem eigen (M : M2) : ∃ (x y : ℂ) (m : ℝ), conj x * x + conj y * y = 1 ∧
    (conj (M 0 0) * M 0 0 + conj (M 1 0) * M 1 0) * x + (conj (M 0 0) * M 0 1 + conj (M 1 0) * M 1 1) * y = m * x ∧
    (conj (M 0 1) * M 0 0 + conj (M 1 1) * M 1 0) * x + (conj (M 0 1) * M 0 1 + conj (M 1 1) * M 1 1) * y = m * y := by
  have hH : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have he := hH.mulVec_eigenvectorBasis 0
  have hu := hH.eigenvectorBasis.orthonormal.1 0
  generalize hH.eigenvalues 0 = m at he
  generalize hH.eigenvectorBasis 0 = e at he hu
  refine ⟨e 0, e 1, m, ?_, ?_, ?_⟩
  · have h := EuclideanSpace.norm_sq_eq e
    rw [hu, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, one_pow] at h
    have t := congrArg Complex.ofReal h
    rw [Complex.ofReal_add, Complex.ofReal_one] at t
    rw [conj_sq, conj_sq]
    exact t.symm
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun he 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun he 1

theorem _root_.Recon.kak : KAK := by
  intro A
  obtain ⟨x, y, m, hn, a0, a1⟩ := eigen A.1
  have hd : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.2
  have c1 := core A x y hn
  have c2 := core A (-conj y) (conj x) (by simp only [map_neg, Complex.conj_conj]; linear_combination hn)
  simp only [map_neg, Complex.conj_conj] at c2
  generalize A.1 0 0 = a at *
  generalize A.1 0 1 = b at *
  generalize A.1 1 0 = c at *
  generalize A.1 1 1 = d at *
  have ho : conj (a * -conj y + b * conj x) * (a * x + b * y) + conj (c * -conj y + d * conj x) * (c * x + d * y) = 0 := by
    simp only [map_add, map_mul, map_neg, Complex.conj_conj]
    linear_combination x * a1 - y * a0
  have ho' : conj (a * x + b * y) * (b * conj x - a * conj y) + conj (c * x + d * y) * (d * conj x - c * conj y) = 0 := by
    have := congrArg conj ho
    rw [map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, map_zero] at this
    linear_combination this
  have dt : (a * x + b * y) * (c * -conj y + d * conj x) - (c * x + d * y) * (a * -conj y + b * conj x) = 1 := by
    linear_combination (conj x * x + conj y * y) * hd + hn
  -- the product of the squared lengths is one
  have pr : (normSq (a * x + b * y) + normSq (c * x + d * y)) * (normSq (a * -conj y + b * conj x) + normSq (c * -conj y + d * conj x)) = 1 := by
    have t := congrArg conj dt
    generalize a * x + b * y = v1 at *
    generalize c * x + d * y = v2 at *
    generalize a * -conj y + b * conj x = w1 at *
    generalize c * -conj y + d * conj x = w2 at *
    rw [map_sub, map_mul, map_mul, map_one] at t
    have : ((normSq v1 : ℂ) + normSq v2) * (normSq w1 + normSq w2) = 1 := by
      rw [← conj_sq, ← conj_sq, ← conj_sq, ← conj_sq]
      linear_combination (conj v1 * w1 + conj v2 * w2) * ho + (conj v1 * conj w2 - conj v2 * conj w1) * dt + t
    exact_mod_cast this
  rcases le_total 1 (normSq (a * x + b * y) + normSq (c * x + d * y)) with h | h
  · exact c1 ho' h
  · refine c2 (by linear_combination -ho) ?_
    by_contra g
    push Not at g
    have g1 := mul_le_mul_of_nonneg_right h (add_nonneg (normSq_nonneg (a * -conj y + b * conj x)) (normSq_nonneg (c * -conj y + d * conj x)))
    linarith

end Recon.Kak
