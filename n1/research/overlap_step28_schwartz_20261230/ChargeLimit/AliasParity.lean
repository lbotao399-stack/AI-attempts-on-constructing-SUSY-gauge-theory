import ChargeLimit.AliasWave

/-! Actual fine translations act by the declared signs at every transverse bit. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}

def Sign (d : Fin 4) (r : ℝ) (χ : Bit → ℝ) :=
  ∀ b, (b d = false → χ (hi b d) = r * χ b) ∧ (b d = true → χ (lo b d) = r * χ b)

lemma off (a : d ≠ k) (b : d ≠ l) (s u : ℝ) : Sign d 1 (parity k l s u) := by
  intro v
  simp [parity,hi_ne a.symm,hi_ne b.symm,lo_ne a.symm,lo_ne b.symm]

lemma left (h : k ≠ l) (a : s^2 = 1) (u : ℝ) : Sign k s (parity k l s u) := by
  intro b
  constructor <;> intro he
  · simp [parity,he,hi_ne h.symm]
  · simp only [parity,lo_self,Bool.false_eq_true,if_false,lo_ne h.symm,he,if_true]
    rw [← mul_assoc,← sq,a]

lemma right (h : k ≠ l) (s : ℝ) (a : u^2 = 1) : Sign l u (parity k l s u) := by
  intro b
  constructor <;> intro he
  · simp [parity,he,hi_ne h,mul_comm]
  · simp only [parity,lo_self,Bool.false_eq_true,if_false,lo_ne h,he,if_true]
    rw [mul_left_comm,← sq,a]

lemma signed (h : Wave j t f) (hd : d ≠ j) (a : Sign d r (parity k l s u)) (y : Sites (N*2)) :
    sector j k l t s u f (y+unitStep d) = r * sector j k l t s u f y ∧
    sector j k l t s u f (y-unitStep d) = r * sector j k l t s u f y := by
  obtain ⟨⟨x,b⟩,rfl⟩ := (Whitney.cells N).surjective y
  rw [Whitney.cells_apply]
  cases e : b d with
  | false =>
    rw [Whitney.step_lo _ e,prev_lo _ e,section_eq,section_eq,section_eq,
      (a b).1 e,hi_ne hd.symm,h.line_minus hd]
    constructor <;> ring
  | true =>
    rw [Whitney.step_hi _ e,prev_hi _ e,section_eq,section_eq,section_eq,
      (a b).2 e,lo_ne hd.symm,h.line_plus hd]
    constructor <;> ring

end ChargeLimit.AxialSchur
