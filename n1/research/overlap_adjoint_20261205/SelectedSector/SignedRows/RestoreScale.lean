import SignedRows.EndWeights

/-! Restore the fine-input factor on a whole row expansion without changing its paths or its signs. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J] {α c R : ℝ}
  {l : F → ℝ} {r : G → ℝ} {t : J → ℝ} {X : Paths Ω α (F ⊕ G) J}

variable {A : Paths Ω α F J}

theorem weighted.scale (h : weighted A.price l t c) (p : 0 ≤ R) :
    weighted (A.scale (R:ℂ)).price l t (R*c) := by
  refine ⟨(A.scale _).nonneg,mul_nonneg p h.pos,h.lhs,h.rhs,fun i => ?_,fun j => ?_⟩
  · simp only [Paths.scale_price,Matrix.smul_apply,smul_eq_mul, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg p,mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row i) p
  · simp only [Paths.scale_price,Matrix.smul_apply,smul_eq_mul, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg p,mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.col j) p

omit [Fintype F] in
theorem relativeRows.smul {M : Matrix F J ℝ} (h : relativeRows M l c) (R : ℝ) :
    relativeRows (R • M) l (R*c) := by
  intro i
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_pow,← Finset.mul_sum]
  simpa only [mul_pow] using mul_le_mul_of_nonneg_left (h i) (sq_nonneg R)

theorem relativeBoth.scale (h : relativeBoth A.price l t c) (p : 0 ≤ R) :
    relativeBoth (A.scale (R:ℂ)).price l t (R*c) := by
  rw [Paths.scale_price,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  exact ⟨h.1.smul _,h.2.smul _⟩

theorem relativeBoth.ordinary (h : relativeBoth A.price (fun _ => 1) (fun _ => 1) c) :
    squareBoth A.price c :=
  ⟨fun i => by simpa only [mul_one] using h.1 i,fun j => by simpa only [mul_one] using h.2 j⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.weighted.scale
#print axioms XuGap.SignedRows.relativeRows.smul
#print axioms XuGap.SignedRows.relativeBoth.scale
#print axioms XuGap.SignedRows.relativeBoth.ordinary
