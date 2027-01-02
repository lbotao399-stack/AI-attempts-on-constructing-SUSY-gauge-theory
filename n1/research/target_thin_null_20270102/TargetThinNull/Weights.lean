import TargetThinNull.Assemble

/-! The weights need sum to one only where the prescribed test is nonzero. Each product is the indicated Schwartz function. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetReconstruction.Periodic.WordN TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : ℕ → ℝ}
  {T : ℕ → Word V → ℂ} {W : Word V → ℂ} {v : V} {U : Set Space}
  {l : ℕ} {g : Fin l → Test} {f : Test} {L : List (Word V)} {P : Word V → Prop}

theorem weighted_pieces (χ : Fin l → Space → ℂ)
    (a : ∀ j x, g j x = χ j x * f x)
    (h : ∀ x, f x ≠ 0 → ∑ j, χ j x = 1) :
    (∀ j, tsupport (g j) ⊆ tsupport f) ∧ f = ∑ j, g j := by
  refine ⟨fun j => closure_mono ?_,?_⟩
  · intro x hx
    exact fun e => hx (by rw [a,e,mul_zero])
  · ext x
    rw [_root_.sum_apply]
    simp_rw [a]
    rw [← Finset.sum_mul]
    by_cases z : f x = 0
    · rw [z,mul_zero]
    · rw [h x z,one_mul]

theorem weights (v : V) (P : Word V → Prop) (per : PeriodicLaws o d T)
    (lim : Limits T W) (cp : IsCompact (closure U)) (ab : above U)
    (s : ∀ w ∈ L, safe U w) (b : tsupport f ⊆ U) (χ : Fin l → Space → ℂ)
    (a : ∀ j x, g j x = χ j x * f x)
    (h : ∀ x, f x ≠ 0 → ∑ j, χ j x = 1) :
    discarded W (thetaPlus o) L P (remainderRow v f g) := by
  obtain ⟨h₁,h₂⟩ := weighted_pieces χ a h
  exact exact_partition v P per lim cp ab s b (fun j => (h₁ j).trans b) h₂

end
end TargetThinNull

#print axioms TargetThinNull.weighted_pieces
#print axioms TargetThinNull.weights
