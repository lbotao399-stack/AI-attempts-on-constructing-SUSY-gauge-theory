import TargetThinQuotient.Grid

/-! The single-label estimate from the original polynomial data, with no input choice of Hilbert realization. -/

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
theorem quantitative (pos : OS W θ) (ab : above U)
    (c : HasCompactSupport f) (s : tsupport f ⊆ U) (us : ∀ w ∈ L, usable A U w)
    (g : growth X M) (p : 0 ≤ C) (b : 0 ≤ D)
    (t : Tendsto err atTop (𝓝 0))
    (span : Submodule.span ℂ (Set.range a) ⊔ Submodule.span ℂ (Set.range n) = ⊤)
    (adj : ∀ i, u i - a i ∈ Submodule.span ℂ (Set.range n))
    (h : ∀ᶠ q in atTop, 0 ≤ err q ∧ measuredLevel W θ L (lower A k U)
      [(v,f)] u n ((k : ℝ)/2) D (M q) (slow C (X q)) (err q)) :
    ∃ R ≥ 0, ∀ᶠ q in atTop, ∃ E : SumOf V,
      uses (lower A k U) E ∧
      ∀ w ∈ L, osNorm W θ (error (v,f) E w) ≤ R * M q ^ (-(9/10 : ℝ)) := by
  obtain ⟨H,norm,inner,comp,ρ,r⟩ := existence pos
  refine estimate r ab c s us g p b t span adj ?_
  filter_upwards [h,(growth_large g).eventually (eventually_ge_atTop 0)] with q j m
  exact ⟨j.1,grid r j.2 b m (Real.exp_pos _).le⟩

end
end TargetThinQuotient

#print axioms TargetThinQuotient.quantitative
