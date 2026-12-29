import ExteriorRead.Trace

/-! The two same-charge traces vanish. Odd complete weights pay
the entire remaining trace, regardless of fine dimension. -/

namespace ExteriorRead
open Matrix

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

theorem dot_cross (X Y V W : Matrix α ι ℂ)
    (hx : dotRe X V = 0) (hy : dotRe Y W = 0) :
    dotRe (X+Y) (V+W) = dotRe X W + dotRe Y V := by
  unfold dotRe at *
  simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    trace_add, Complex.add_re]
  linarith

theorem dot_le_product (X V : Matrix α ι ℂ) {d u v : ℝ}
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : energy X ≤ d * u^2) (hy : energy V ≤ d * v^2) :
    dotRe X V ≤ d * u * v := by
  have h : dotRe X V ^ 2 ≤ (d * u * v)^2 := by
    apply (dot_sq X V).trans
    apply (mul_le_mul hx hy (energy_nonneg V) (mul_nonneg hd (sq_nonneg u))).trans
    exact le_of_eq (by ring)
  exact le_of_sq_le_sq h (by positivity)

/-- Columns of V and X are created and contracted slots. The
subscripts indicate the input charge class before the operation. -/
structure Split (V X : Matrix α ι ℂ) (d u v : ℝ) where
  evenCreate : Matrix α ι ℂ
  oddCreate : Matrix α ι ℂ
  evenContract : Matrix α ι ℂ
  oddContract : Matrix α ι ℂ
  creation : V = evenCreate + oddCreate
  contraction : X = evenContract + oddContract
  even_same : dotRe evenContract evenCreate = 0
  odd_same : dotRe oddContract oddCreate = 0
  even_l : energy evenCreate ≤ d*u^2
  odd_l : energy oddCreate ≤ d*v^2
  even_r : energy evenContract ≤ d*u^2
  odd_r : energy oddContract ≤ d*v^2

theorem cross_price {V X : Matrix α ι ℂ} {d u v : ℝ} (S : Split V X d u v)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    dotRe X V ≤ 2*d*u*v := by
  rw [congrArg₂ dotRe S.contraction S.creation, dot_cross _ _ _ _ S.even_same S.odd_same]
  have h₁ := dot_le_product _ _ hd hu hv S.even_r S.odd_l
  have h₂ := dot_le_product _ _ hd hv hu S.odd_r S.even_l
  linarith

/-- No inverse of a retained Gram. This also applies at full occupancy. -/
theorem single_price (V : Matrix α ι ℂ) (H : Matrix ι ι ℂ) (C : Matrix ι β ℂ)
    {m d u v : ℝ} (hh : H + Hᴴ = (2 * (m : ℂ)) • (C * Cᴴ))
    (S : Split V (V*H) d u v) (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    m * energy (V*C) ≤ 2*d*u*v := by
  rw [trace_price V H C hh]
  exact cross_price S hd hu hv

theorem uncut_price (V : Matrix α ι ℂ) (B : Matrix ι β ℂ) (K J : Matrix β β ℂ)
    [DecidableEq β] {m d u v : ℝ} (hk : K + Kᴴ = (2 * (m : ℂ)) • (K * Kᴴ))
    (hj : J * Jᴴ = 1) (S : Split V (V*(B*K*Bᴴ)) d u v)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    m * energy (V*(B*K*J)) ≤ 2*d*u*v :=
  single_price V _ _ (retained_real B K J hk hj) S hd hu hv

end ExteriorRead

#print axioms ExteriorRead.dot_cross
#print axioms ExteriorRead.dot_le_product
#print axioms ExteriorRead.Split
#print axioms ExteriorRead.cross_price
#print axioms ExteriorRead.single_price
#print axioms ExteriorRead.uncut_price
