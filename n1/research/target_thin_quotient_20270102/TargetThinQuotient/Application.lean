import TargetThinQuotient.Uniform

/-! Taking twice-dimension k, extract common interior approximants on the actual forward words. The given ratio sequence is preserved. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable [AddCommGroup V] [Module ℂ V] {A : ℕ → Set V}
  {U : Set Space} {k : ℕ} {f : Test} {v : V} {E : SumOf V}
variable {B I₁ I₂ : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [Fintype I₁] [Fintype I₂] {a u : I₁ → B} {n : I₂ → B}
    {X M err : ℕ → ℝ} {C D : ℝ}
theorem estimate (r : realizes W θ ρ) (ab : above U)
    (c : HasCompactSupport f) (s : tsupport f ⊆ U) (us : ∀ w ∈ L, usable A U w)
    (g : growth X M) (p : 0 ≤ C) (b : 0 ≤ D)
    (t : Tendsto err atTop (𝓝 0))
    (span : Submodule.span ℂ (Set.range a) ⊔ Submodule.span ℂ (Set.range n) = ⊤)
    (adj : ∀ i, u i - a i ∈ Submodule.span ℂ (Set.range n))
    (h : ∀ᶠ q in atTop, 0 ≤ err q ∧ level (columnSpan ρ L (lower A k U))
      (batch ρ L [(v,f)]) u n ((k : ℝ)/2) D (M q) (slow C (X q)) (err q)) :
    ∃ R ≥ 0, ∀ᶠ q in atTop, ∃ E : SumOf V,
      uses (lower A k U) E ∧
      ∀ w ∈ L, osNorm W θ (error (v,f) E w) ≤ R * M q ^ (-(9/10 : ℝ)) := by
  obtain ⟨R,y,z⟩ := sharper g p b t span adj h
  refine ⟨R + 1,by positivity,?_⟩
  filter_upwards [z,(growth_large g).eventually (eventually_gt_atTop 0)] with q l m
  apply extract r ab c s us
  apply lt_of_le_of_lt l
  exact mul_lt_mul_of_pos_right (lt_add_one R) (Real.rpow_pos_of_pos m _)

end
end TargetThinQuotient

#print axioms TargetThinQuotient.estimate
