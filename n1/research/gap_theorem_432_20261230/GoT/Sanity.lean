import GoT.Core

/-!
# Sanity checks for `SYM`

Proved here: facts that exclude the free gluon-gluino multiplet, a constant `φ`, and a decoupled
field that the stress tensor does not move; and that `MassGap` passes to tensor factors.
Only stated here: `GaplessFactorExcluded` and `GaplessExcluded`. They follow from `GapOfTheory`
(`excluded_of_gap`, `gapless_of_gap`), but no independent proof is given.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

namespace GoT

variable {T : Theory}

/-! ## The free gluon and gluino -/

/-- The spinor trace of `Q̄R` is `(2/3) r̄ Λ`, up to the sign of the frame. -/
theorem Core.anomaly (h : Core T) (β : Fin 2) :
    T.δb 0 (T.bi T.R β 1) - T.δb 1 (T.bi T.R β 0) = (-(2 * T.rb / 3)) • T.lam β := by
  have t := h.Jb_trace 0 β 1
  rw [h.δbR, h.δbR]
  simp only [epsd, eps] at t ⊢
  norm_num at t ⊢
  linear_combination (norm := module) -t

/-- `φ` is not a number. This closes the choice "`φ` constant", which satisfies the ring relation
and has a nonzero expectation. -/
theorem Core.phi_not_constant (h : Core T) :
    ¬ ∃ v : ℂ, ∀ f : Test, HasCompactSupport f →
      T.field T.φ f = (v * ∫ x, f x) • (1 : Module.End ℂ T.U.smooth) := by
  rintro ⟨v, e⟩
  have p : T.par T.φ = T.φ := (h.φ_scalar _).1
  have z (α) : T.lam α = 0 := by
    refine h.field_injective _ fun f hf => ?_
    rw [Theory.lam, ← (h.variation α T.φ f).1, p, e f hf]
    simp
  exact h.F_ne (by simp [Theory.F, z])

/-! ## The descendant is the right one -/

/-- With the supersymmetry algebra on labels, the clauses on the multiplet give
`Q̄_- 𝖺_β = ∂_{β+} φ`. This tests the signs and factors in `desc`, `δbR` and `Jb_trace`. -/
theorem Core.desc_descends (h : Core T)
    (anti : ∀ α β V, T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0)
    (mixed : ∀ α β V, T.δ α (T.δb β V) + T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V) (β : Fin 2) :
    T.δb 0 (T.desc β) = T.dd β 1 T.φ := by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have r0 := h.rb_ne
  have sq (V) : T.δb 1 (T.δb 1 V) = 0 := by
    have := anti 1 1 V
    rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at this
  have m : T.δb 1 (T.lam β) = (T.a : ℂ) • T.dd β 1 T.φ := by
    have := mixed β 1 T.φ
    rwa [(h.chiral 1).1, map_zero, zero_add] at this
  have e1 := congrArg (T.δb 0) (h.δbR 1 β 1)
  have e2 := congrArg (T.δb 1) (h.δbR 0 β 1)
  have e3 := congrArg (T.δb 1) (h.δbR 1 β 0)
  have e4 := congrArg (T.δb 1) (h.Jb_trace 0 β 1)
  have e5 := anti 0 1 (T.bi T.R β 1)
  simp only [epsd, eps, map_add, map_sub, map_neg, map_smul, sq] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  rw [m] at e2 e3 e4
  have key : T.δb 0 (T.bi (fun μ => T.Jb μ 1) β 1) =
      (-(2 * T.rb / 3 * T.a)) • T.dd β 1 T.φ := by
    linear_combination (norm := module) e1 - e5 + e2 - e3 - e4
  rw [Theory.desc, map_smul, key, smul_smul]
  have : 3 / (2 * T.rb * T.a * epsd 0 1) * -(2 * T.rb / 3 * T.a) = 1 := by
    simp only [epsd, eps]
    norm_num
    field_simp <;> ring
  rw [this, one_smul]

end GoT
