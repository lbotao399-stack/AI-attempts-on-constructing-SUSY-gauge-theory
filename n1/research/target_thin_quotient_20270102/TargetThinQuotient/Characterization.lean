import TargetThinQuotient.Slack

/-! A vanishing quotient seminorm is equivalent to the original measured generation estimate. The constants impose no uniform cost constraint on the coefficients of the approximants. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable [AddCommGroup V] [Module ℂ V] {A : ℕ → Set V}
  {U : Set Space} {k : ℕ} {f : Test} {v : V} {E : SumOf V}
def vanishing (ρ : Word V → H) (A : ℕ → Set V) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ A k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable A U w) → ‖slot ρ L A k U v f‖ = 0

theorem characterization (r : realizes W θ ρ) :
    original W θ A ↔ vanishing ρ A := by
  constructor
  · intro h k hk v hv f U cf op cp a s L u
    obtain ⟨C,R,t,d⟩ := h k hk v hv f U cf op cp a s L u
    have z : Tendsto (fun q => |C| * R q ^ (-(4/5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (y := (4/5 : ℝ)) (by norm_num)).comp t).const_mul |C|
    refine le_antisymm (ge_of_tendsto z ?_) (norm_nonneg _)
    filter_upwards [d,t.eventually (eventually_gt_atTop 0)] with q b hq
    obtain ⟨E,e,g⟩ := b
    have y := Real.rpow_nonneg hq.le (-(4/5 : ℝ))
    exact bound r a cf s u e (mul_nonneg (abs_nonneg _) y) fun w hw =>
      (g w hw).trans (mul_le_mul_of_nonneg_right (le_abs_self _) y)
  · intro h k hk v hv f U cf op cp a s L u
    refine ⟨1,fun q => (q : ℝ),tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with q hq
    apply extract r a cf s u
    rw [h k hk v hv f U cf op cp a s L u]
    positivity

end
end TargetThinQuotient

#print axioms TargetThinQuotient.vanishing
#print axioms TargetThinQuotient.characterization
