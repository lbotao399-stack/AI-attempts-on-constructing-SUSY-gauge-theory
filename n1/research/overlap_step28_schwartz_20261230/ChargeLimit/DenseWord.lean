import ChargeLimit.HeatFlow

/-! A bounded map descends through the null space of the word
evaluation and extends to the whole Hilbert space. No completion
or topology on the formal input is needed. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Words (D E : Type) [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  eval : D →ₗ[ℂ] E
  total : DenseRange eval

namespace Words
variable (W : Words D E) {C : ℝ}

omit [CompleteSpace E] in
theorem extend {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (a : D →ₗ[ℂ] F) (ha : ∀ x, ‖a x‖ ≤ C * ‖W.eval x‖) :
    ∃ A : E →L[ℂ] F, ∀ x, A (W.eval x) = a x := by
  let V := W.eval.range
  obtain ⟨l,hl⟩ := W.eval.rangeRestrict.exists_rightInverse_of_surjective
    W.eval.range_rangeRestrict
  have he (v : V) : W.eval (l v) = (v:E) :=
    congrArg Subtype.val (DFunLike.congr_fun hl v)
  let g := a.comp l
  have hc (v : V) : ‖g v‖ ≤ C * ‖v‖ := by
    change ‖a (l v)‖ ≤ C * ‖(v:E)‖
    simpa only [he] using ha (l v)
  let G := g.mkContinuous C hc
  have hd : DenseRange V.subtypeL := W.total.mono fun x hx => ⟨⟨x,hx⟩,rfl⟩
  refine ⟨G.extend V.subtypeL,fun x => ?_⟩
  refine (G.extend_eq hd V.subtypeₗᵢ.isometry.isUniformInducing (W.eval.rangeRestrict x)).trans ?_
  change a (l (W.eval.rangeRestrict x)) = a x
  rw [← sub_eq_zero,← map_sub]
  apply norm_le_zero_iff.mp
  refine (ha _).trans ?_
  rw [map_sub,he]
  simp

omit [CompleteSpace E] in
theorem vector_bound {v : E} (h : ∀ x, ‖⟪v,W.eval x⟫_ℂ‖ ≤ C * ‖W.eval x‖)
    (hc : 0 ≤ C) : ‖v‖ ≤ C := by
  rcases (norm_nonneg v).eq_or_lt with hm|hm
  · exact hm.symm.le.trans hc
  have hh : ‖⟪v,v⟫_ℂ‖ ≤ C * ‖v‖ := W.total.induction_on
    (p:=fun w => ‖⟪v,w⟫_ℂ‖ ≤ C * ‖w‖) v (isClosed_le (by fun_prop) (by fun_prop)) h
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),pow_two] at hh
  exact le_of_mul_le_mul_right hh hm

theorem represent (a : D →ₗ[ℂ] ℂ) (ha : ∀ x, ‖a x‖ ≤ C * ‖W.eval x‖) :
    ∃ v : E, ∀ x, ⟪v,W.eval x⟫_ℂ = a x := by
  obtain ⟨A,hA⟩ := W.extend a ha
  exact ⟨(InnerProductSpace.toDual ℂ E).symm A,fun x =>
    InnerProductSpace.toDual_symm_apply.trans (hA x)⟩

end Words
end ChargeLimit.Heat
