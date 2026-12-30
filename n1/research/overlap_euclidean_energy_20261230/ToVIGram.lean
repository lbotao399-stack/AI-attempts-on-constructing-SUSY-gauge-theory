import ToVBound

/-! A two-index limit of reflected matrix entries gives a norm limit.
No assumption on separability of the state space is needed. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace OSInsertion
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_limit (v : ℕ → H) (z : ℂ)
    (h : Tendsto (fun k : ℕ × ℕ => ⟪v k.1,v k.2⟫_ℂ) atTop (𝓝 z)) :
    ∃ y, Tendsto v atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  rw [← prod_atTop_atTop_eq] at h ⊢
  have d := h.comp tendsto_diag
  have c : Tendsto (fun k : ℕ × ℕ => ⟪v k.1 - v k.2,v k.1 - v k.2⟫_ℂ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have e := ((d.comp tendsto_fst).sub (h.comp
      (tendsto_snd.prodMk tendsto_fst))).sub (h.sub (d.comp tendsto_snd))
    simpa only [Function.comp_def,inner_sub_left,inner_sub_right,sub_self] using e
  have r := ((Complex.continuous_re.tendsto _).comp c).sqrt
  have eq (x y : H) : dist x y = √((⟪x-y,x-y⟫_ℂ).re) :=
    (dist_eq_norm x y).trans (norm_eq_sqrt_re_inner (𝕜 := ℂ) _)
  simp only [eq]
  simpa only [Function.comp_def,Complex.zero_re,Real.sqrt_zero] using r

#print axioms OSInsertion.norm_limit
end OSInsertion
