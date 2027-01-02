import TargetThinQuotient.Lower

/-! Both inequalities in the simultaneous infimum characterization. Extraction allows any positive slack, independently of the list length. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable [AddCommGroup V] [Module ℂ V] {A : ℕ → Set V}
  {U : Set Space} {k : ℕ} {f : Test} {v : V} {E : SumOf V}
theorem bound (r : realizes W θ ρ) (a : above U)
    (c : HasCompactSupport f) (s : tsupport f ⊆ U) (u : ∀ w ∈ L, usable A U w)
    (b : uses (lower A k U) E) {B : ℝ} (p : 0 ≤ B)
    (e : ∀ w ∈ L, osNorm W θ (error (v,f) E w) ≤ B) :
    ‖slot ρ L A k U v f‖ ≤ B :=
  (sub_le _ b).trans ((uniform r a c s u b p).mpr e)

theorem extract (r : realizes W θ ρ) (a : above U)
    (c : HasCompactSupport f) (s : tsupport f ⊆ U) (u : ∀ w ∈ L, usable A U w)
    {B : ℝ} (b : ‖slot ρ L A k U v f‖ < B) :
    ∃ E : SumOf V, uses (lower A k U) E ∧
      ∀ w ∈ L, osNorm W θ (error (v,f) E w) ≤ B := by
  obtain ⟨E,e,g⟩ := close (ρ := ρ) (P := lower A k U) (batch ρ L [(v,f)])
    (sub_pos.mpr b)
  refine ⟨E,e,(uniform r a c s u e ((norm_nonneg _).trans b.le)).mp ?_⟩
  unfold slot at g
  rw [add_sub_cancel] at g
  exact g.le

end
end TargetThinQuotient

#print axioms TargetThinQuotient.bound
#print axioms TargetThinQuotient.extract
