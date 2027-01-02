import PathMaximum.Predictable

/-! Subtract the logarithm of the one-step moment bound before applying the stopping estimate. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
variable {n m : ℕ} {p a : Config n → Config m → ℝ}
    (P : BlockNoise.Transition p) (c : Continuous (Function.uncurry a))
    {A : ℝ} (hA : 0 < A)
    (moment : ∀ U, (∫ V, p U V * Real.exp (a U V) ∂linkMeasure m) ≤ A)

def centered (a : Config n → Config m → ℝ) (A : ℝ) (U : Config n) (V : Config m) :=
  a U V - Real.log A

include P c hA moment in
theorem one : Law (linkMeasure m) p (centered a A) (centered a A) := by
  have t : Measurable (Function.uncurry (centered a A)) := c.measurable.sub measurable_const
  have d : Data p (centered a A) (centered a A) :=
    ⟨P.joint,t,t,fun _ _ => le_rfl,fun U V => (P.pos U V).le,P.bounded⟩
  refine ⟨d,P.total,?_⟩
  haveI := BlockNoise.finite m
  intro U z
  have v : Continuous (fun V => a U V) := c.comp (continuous_const.prodMk continuous_id)
  have i := (WilsonMoment.compact_int ((P.section_cont U).mul v.rexp)).div_const A
  refine (integral_mono (cap_int d U z) i ?_).trans ?_
  · intro V
    dsimp only
    have e : Real.exp (a U V)/A = Real.exp (centered a A U V) := by
      rw [centered,Real.exp_sub,Real.exp_log hA]
    rw [Pi.mul_apply,mul_div_assoc,e]
    apply mul_le_mul_of_nonneg_left _ (P.pos U V).le
    apply Real.exp_le_exp.mpr
    unfold cap
    split
    · assumption
    · exact le_rfl
  · rw [integral_div]
    exact (div_le_one hA).mpr (moment U)

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.centered
#print axioms XuGap.PathMaximum.one
