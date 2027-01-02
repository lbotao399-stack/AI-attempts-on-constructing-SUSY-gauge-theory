import TargetThinQuotient.Quantitative

/-! The common schedule and the two finite families are fixed before varying the interior scale. A different set of fields may be used for each application of the original estimate. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable [AddCommGroup V] [Module ℂ V] {A : ℕ → Set V}
  {U : Set Space} {k : ℕ} {f : Test} {v : V} {E : SumOf V}
variable {X M : ℕ → ℝ}
def input (W : Word V → ℂ) (θ : Word V → Word V)
    (A : ℕ → Set V) (X M : ℕ → ℝ) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ A k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable A U w) →
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B)
      (_ : FiniteDimensional ℂ B) (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (a u : I → B) (n : J → B) (C D : ℝ) (err : ℕ → ℝ),
      0 ≤ C ∧ 0 ≤ D ∧ Tendsto err atTop (𝓝 0) ∧
      Submodule.span ℂ (Set.range a) ⊔ Submodule.span ℂ (Set.range n) = ⊤ ∧
      (∀ i, u i - a i ∈ Submodule.span ℂ (Set.range n)) ∧
      ∀ᶠ q in atTop, 0 ≤ err q ∧ measuredLevel W θ L (lower A k U)
        [(v,f)] u n ((k : ℝ)/2) D (M q) (slow C (X q)) (err q)

theorem original_estimate (pos : OS W θ) (g : growth X M) (h : input W θ A X M) :
    original W θ A := by
  intro k hk v hv f U cf op cp ab s L us
  obtain ⟨B,g₁,g₂,g₃,I,J,g₄,g₅,a,u,n,C,D,err,p,b,t,sp,ad,l⟩ :=
    h k hk v hv f U cf op cp ab s L us
  obtain ⟨R,y,z⟩ := quantitative pos ab cf s us g p b t sp ad l
  refine ⟨R,M,growth_large g,?_⟩
  filter_upwards [z,(growth_large g).eventually (eventually_ge_atTop 1)] with q j m
  obtain ⟨E,e,r⟩ := j
  exact ⟨E,e,fun w hw => (r w hw).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le m (by norm_num)) y)⟩

end
end TargetThinQuotient

#print axioms TargetThinQuotient.input
#print axioms TargetThinQuotient.original_estimate
