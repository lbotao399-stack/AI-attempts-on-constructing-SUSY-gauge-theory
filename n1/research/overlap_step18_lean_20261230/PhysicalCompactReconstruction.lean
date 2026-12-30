import ActualCompactReconstruction
import TargetReflectionInvolution
import HierarchyTranslationLaws
import SchwartzTranslationContinuity

/-! Target-specific Step18→19(a) reconstruction. Both analytic tensor
and field reflection coefficients are concrete. The one Step17 common
source translation law yields the two OS balance laws, and continuity
of parameterized Schwartz translation proves both scalar continuity laws.
The only further translation estimate is the actual bounded diagonal
orbit of the canonical contact-completed hierarchy. -/
noncomputable section
open Filter
open scoped Topology SchwartzMap ComplexOrder Matrix
namespace Step18Prep
open Step18.Canonical YM.Analysis Step19Prep.Actual

def physicalTranslationRegularity (S : Hierarchy) (axis : Fin 4) (u : ℝ)
    (hS : HierarchyTranslationInvariant S)
    (hbound : ∀ w, ∃ B : ℝ, ∀ t,
      ‖halfGram S actualJointTensor targetLabelReflection axis u w (timeShift t w)‖ ≤ B) :
    Step19Prep.Canonical.TranslationRegularity S actualJointTensor targetLabelReflection axis u :=
  correlationInputOfBound S targetLabelReflection axis u
    (source_time_balance S targetLabelReflection axis u hS)
    (source_space_invariance S targetLabelReflection axis u hS) hbound

/-- The physical coefficient convention, common compact Step16 limit
extension, full Schwartz positive-halfword Gram, correction, and normalized
bounded translation flow are connected in one typed receiver. The actual
physical finite comparison/normalization, full source selection, source
correction identity, common source translation law and diagonal bound
are explicit, unproved suppliers, rather than operator assumptions. -/
theorem reconstructPhysicalCompact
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
      ‖Step19Prep.Canonical.vacuum S' actualJointTensor targetLabelReflection axis q hpos‖ = 1 ∧
      (∀ t, F.E t (Step19Prep.Canonical.vacuum S' actualJointTensor targetLabelReflection axis q hpos) =
          Step19Prep.Canonical.vacuum S' actualJointTensor targetLabelReflection axis q hpos) ∧
      (∀ v, F.U v (Step19Prep.Canonical.vacuum S' actualJointTensor targetLabelReflection axis q hpos) =
          Step19Prep.Canonical.vacuum S' actualJointTensor targetLabelReflection axis q hpos) :=
  reconstructOfCompactSourceData d16 q d A hA hid
    (physicalTranslationRegularity S' axis q hS hbound) N a β c Z hden hidentify

#print axioms physicalTranslationRegularity
#print axioms reconstructPhysicalCompact
end Step18Prep
