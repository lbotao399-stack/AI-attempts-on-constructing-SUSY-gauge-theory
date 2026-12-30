import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Borel operators through finite closed certificates

The certificate may not be unique and no choice of certificate
is used as a random variable.
-/

noncomputable section
open Set
namespace XuGap.SharpLow

theorem graph_read {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z]
    [SigmaCompactSpace (X × Y × Z)] {f : Ω → X} {g : Ω → Y}
    (hf : Measurable f) (J : X → Y → Z → Prop)
    (hj : IsClosed {p : X × Y × Z | J p.1 p.2.1 p.2.2})
    (he : ∀ ω y, (∃ z, J (f ω) y z) ↔ g ω = y) :
    Measurable g := by
  apply measurable_of_isClosed
  intro s hs
  let K : Set (X × Y × Z) := {p | J p.1 p.2.1 p.2.2 ∧ p.2.1 ∈ s}
  have hk : IsClosed K :=
    hj.inter (hs.preimage (continuous_fst.comp continuous_snd))
  have hσ : IsSigmaCompact K := isSigmaCompact_univ.of_isClosed_subset hk (subset_univ _)
  have h1 : g ⁻¹' s = f ⁻¹' (Prod.fst '' K) := by
    ext ω
    constructor
    · intro h
      obtain ⟨z,hz⟩ := (he ω (g ω)).mpr rfl
      exact ⟨(f ω,g ω,z),⟨hz,h⟩,rfl⟩
    · rintro ⟨⟨x,y,z⟩,⟨h,h'⟩,hx⟩
      change x = f ω at hx
      subst x
      change g ω ∈ s
      rw [(he ω y).mp ⟨z,h⟩]
      exact h'
  rw [h1]
  apply hf
  obtain ⟨K',hK,hK'⟩ := hσ.image continuous_fst
  rw [← hK']
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

theorem operator_proper (E Y : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y] :
    ProperSpace (E →L[ℂ] Y) := by
  haveI : FiniteDimensional ℂ (E →L[ℂ] Y) :=
    FiniteDimensional.of_injective
      (ContinuousLinearMap.coeLM ℂ : (E →L[ℂ] Y) →ₗ[ℂ] (E →ₗ[ℂ] Y))
      ContinuousLinearMap.coe_injective
  exact FiniteDimensional.proper ℂ _

#print axioms XuGap.SharpLow.graph_read
#print axioms XuGap.SharpLow.operator_proper

end XuGap.SharpLow
