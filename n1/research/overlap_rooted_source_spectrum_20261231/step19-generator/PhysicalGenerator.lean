import GeneratorDomain
import PhysicalCompactReconstruction

/-! Direct extension of adopted #2107/#2091 compact physical RP and
bounded OS translation reconstruction. Same hierarchy, reflected kernel,
zero-point normalization, Hilbert completion, and time/transverse action;
no new operator hypothesis, Hilbert choice or spectral-cone claim. -/
set_option autoImplicit false
noncomputable section
open scoped Topology NNReal InnerProductSpace SchwartzMap Matrix
open Filter Set Step18.Canonical YM.Analysis Step19Prep.Actual
namespace Step18Prep
open Step19Prep.Generator

theorem reconstructPhysicalCompactGenerator
    (d16 : Step16CompactData) {S' : Hierarchy}
    {axis : Fin 4} {u : ℝ} (q : ℝ)
    (d : CompactRPSourceData d16.hierarchy targetLabelReflection axis u)
    (A : HalfWord axis u → HalfWord axis u →₀ ℂ)
    (hA : A (emptyHalfWord axis u) = Finsupp.single (emptyHalfWord axis u) 1)
    (hid : ∀ x y, halfGram S' actualJointTensor targetLabelReflection axis q x y =
      correctedKernel (halfGram d16.hierarchy actualJointTensor targetLabelReflection axis u) A
        (x.translateNormal u) (y.translateNormal u))
    (hS : HierarchyTranslationInvariant S')
    (hbound : ∀ w, ∃ B : ℝ, ∀ t,
      ‖halfGram S' actualJointTensor targetLabelReflection axis q w (timeShift t w)‖ ≤ B)
    (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (c : Paper.SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hden : ∀ p j, Paper.latticeIntegral (N := N p j) (β p j) c (fun _ => 1) ≠ 0)
    (hidentify : ∀ p, Tendsto (fun j =>
      Paper.latticeCorrelation (N := N p j) (a p j) (β p j) c (Z p j) Fin.elim0 emptyTest -
      d.cutoff p j 0 Fin.elim0 compactUnitTest) atTop (𝓝 0)) :
    ∃ hpos : NNKernel (halfGram S' actualJointTensor targetLabelReflection axis q),
      ∃ F : Paper.CanonicalOS.TranslationFlow
        (Step19Prep.Canonical.completion S' actualJointTensor targetLabelReflection axis q hpos)
        (physicalTranslationRegularity S' axis q hS hbound).translations,
      IsSelfAdjoint (generator F) ∧ (generator F).IsClosed ∧
      Dense ((generator F).domain : Set (Step19Prep.Canonical.completion S'
        actualJointTensor targetLabelReflection axis q hpos).H) ∧
      (∀ x : (generator F).domain,0≤(inner ℂ
        (x : (Step19Prep.Canonical.completion S' actualJointTensor targetLabelReflection axis q hpos).H)
        (generator F x)).re) ∧
      (∃ Ω : (generator F).domain,
        (Ω : (Step19Prep.Canonical.completion S' actualJointTensor targetLabelReflection axis q hpos).H)=
          Step19Prep.Canonical.vacuum S' actualJointTensor targetLabelReflection axis q hpos ∧
        ‖(Ω : (Step19Prep.Canonical.completion S' actualJointTensor targetLabelReflection axis q hpos).H)‖=1 ∧
        generator F Ω=0 ∧
        (∀ t,F.E t Ω=Ω) ∧ (∀ v,F.U v Ω=Ω)) := by
  obtain ⟨hpos,F,hn,ht,hs⟩ := reconstructPhysicalCompact d16 q d A hA hid hS hbound N a β c Z hden hidentify
  obtain ⟨Ω,hΩ,hΩ0⟩ := fixed_vector_generator_zero F
    (Step19Prep.Canonical.vacuum S' actualJointTensor targetLabelReflection axis q hpos) ht
  refine ⟨hpos,F,generator_selfAdjoint F,generator_closed F,domain_dense F,generator_nonneg F,
    Ω,hΩ,?_,hΩ0,?_,?_⟩
  · rw [hΩ]
    exact hn
  · intro t
    rw [hΩ]
    exact ht t
  · intro v
    rw [hΩ]
    exact hs v

end Step18Prep
