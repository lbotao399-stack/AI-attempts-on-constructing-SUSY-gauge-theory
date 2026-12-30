import EqClaim

/-!
# Evaluation at every finite power of the charged scalar
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open SectorSign SectorSymmetry CyclicSpectrum
namespace SignedMoments
variable {T : Theory}

theorem powers {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {ρ : T.L →ₗ[ℂ] C(X,ℂ)} {σ : X ≃ₜ X} {D : (E4 → ℂ) → Module.End ℂ T.U.smooth}
    {w : Set X → T.H} (f : Signs μ (ρ T.φ) σ)
    (e : Equations T μ D (fun V => ρ V) w) (n : ℕ) (a : Chiral T T.φ) :
    (∃ F, Reconstructs T D (fun _ : Fin n => T.φ) (T.Ω : T.H) T.Ω F) ∧
      ∀ F, Reconstructs T D (fun _ : Fin n => T.φ) (T.Ω : T.H) T.Ω F →
        ∀ x : Fin n → E4, Function.Injective x →
          F x = (∫ t, ρ T.φ t ^ n ∂μ) ∧ (Odd n → F x = 0) := by
  obtain ⟨_,h,k,_⟩ := e (fun _ : Fin n => T.φ) (fun _ => a)
  refine ⟨h,?_⟩
  intro F t x hx
  have j := k F t x hx
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at j
  exact ⟨j,fun odd => j.trans (f.2.2.2.2.1 n odd)⟩

#print axioms SignedMoments.powers
end SignedMoments
