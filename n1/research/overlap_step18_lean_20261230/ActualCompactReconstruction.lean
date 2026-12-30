import Step16CompactBinding
import CompactGramLimit
import CutoffConvergence
import CanonicalSourceFlow

/-! Integrated Step16→18→19(a) receiver using the actual Schwartz tensor and
the explicit support-preserving compact cutoff. The topology and kernel
convergence are proved, not source premises. The compact source data and
finite comparison, actual field reflection, scalar correction identities and
translation regularity remain physical inputs. -/
noncomputable section
open Filter
open scoped Topology BigOperators ComplexOrder Matrix SchwartzMap
namespace Step18Prep
open Step18.Canonical YM.Analysis

/-- Genuine full-halfword positivity, extended from exactly the compact family
by a concrete Schwartz-convergent approximation. -/
theorem CompactRPSourceData.positive {S R axis u}
    (d : CompactRPSourceData S R axis u) :
    NNKernel (halfGram S actualJointTensor R axis u) := by
  refine PSD_of_word_approx
    (fun w v : CompactHalfWord axis u => halfGram S actualJointTensor R axis u w.val v.val)
    _ d.positiveCore (fun n w => w.compactCutoff n) ?_
  intro w v
  have h := actual_compactGram_tendsto S R axis u w v
  simpa only [compactSourceGram_eq S actualJointTensor] using h

@[simp] theorem empty_translateNormal (axis : Fin 4) (u q : ℝ) :
    (emptyHalfWord axis q).translateNormal u = emptyHalfWord axis u := by
  apply Subtype.ext
  exact Step19Prep.Actual.emptyWord_translate _

/-- A source correction preserving the empty word preserves normalization
under the actual plane shift. The unit is not renormalized after completion. -/
theorem correctedSourceUnit {S S' : Hierarchy} {R : LabelReflection} {axis : Fin 4}
    {u q : ℝ}
    (h : S 0 Fin.elim0 emptyTest = 1)
    (A : HalfWord axis u → HalfWord axis u →₀ ℂ)
    (hA : A (emptyHalfWord axis u) = Finsupp.single (emptyHalfWord axis u) 1)
    (hid : ∀ x y, halfGram S' actualJointTensor R axis q x y =
      correctedKernel (halfGram S actualJointTensor R axis u) A
        (x.translateNormal u) (y.translateNormal u)) :
    S' 0 Fin.elim0 emptyTest = 1 := by
  have he := hid (emptyHalfWord axis q) (emptyHalfWord axis q)
  rw [empty_translateNormal] at he
  unfold correctedKernel at he
  rw [hA] at he
  simp only [Finsupp.sum_single_index, star_one, one_mul, mul_one,
    mul_zero, zero_mul, star_zero] at he
  rw [halfGram_vacuum S actualJointTensor R axis u h] at he
  simpa [halfGram, emptyHalfWord] using he

/-- Source-dependent bounded reconstruction on the same contact-corrected
hierarchy and its unit, from Step16's particular compact-limit extension. -/
theorem reconstructOfCompactSourceData
    (d16 : Step16CompactData) {S' : Hierarchy} {R : LabelReflection}
    {axis : Fin 4} {u : ℝ} (q : ℝ)
    (d : CompactRPSourceData d16.hierarchy R axis u)
    (A : HalfWord axis u → HalfWord axis u →₀ ℂ)
    (hA : A (emptyHalfWord axis u) = Finsupp.single (emptyHalfWord axis u) 1)
    (hid : ∀ x y, halfGram S' actualJointTensor R axis q x y =
      correctedKernel (halfGram d16.hierarchy actualJointTensor R axis u) A
        (x.translateNormal u) (y.translateNormal u))
    (hreg : Step19Prep.Canonical.TranslationRegularity S' actualJointTensor R axis q)
    (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (c : Paper.SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hden : ∀ p j, Paper.latticeIntegral (N := N p j) (β p j) c (fun _ => 1) ≠ 0)
    (hidentify : ∀ p, Tendsto (fun j =>
      Paper.latticeCorrelation (N := N p j) (a p j) (β p j) c (Z p j) Fin.elim0 emptyTest -
      d.cutoff p j 0 Fin.elim0 compactUnitTest) atTop (𝓝 0)) :
    ∃ hpos : NNKernel (halfGram S' actualJointTensor R axis q),
      ∃ F : Paper.CanonicalOS.TranslationFlow
        (Step19Prep.Canonical.completion S' actualJointTensor R axis q hpos) hreg.translations,
      ‖Step19Prep.Canonical.vacuum S' actualJointTensor R axis q hpos‖ = 1 ∧
      (∀ t, F.E t (Step19Prep.Canonical.vacuum S' actualJointTensor R axis q hpos) =
          Step19Prep.Canonical.vacuum S' actualJointTensor R axis q hpos) ∧
      (∀ v, F.U v (Step19Prep.Canonical.vacuum S' actualJointTensor R axis q hpos) =
          Step19Prep.Canonical.vacuum S' actualJointTensor R axis q hpos) := by
  have hpos := actualCorrectedPlanePSD d16.hierarchy S' actualJointTensor R axis u q
    d.positive A (fun x => x.translateNormal u) hid
  have hunit := correctedSourceUnit (d.unit N a β c Z hden hidentify) A hA hid
  exact ⟨hpos, Step19Prep.Canonical.normalized_source_translation_flow S'
    actualJointTensor R axis q hpos hreg hunit⟩

#print axioms CompactRPSourceData.positive
#print axioms empty_translateNormal
#print axioms correctedSourceUnit
#print axioms reconstructOfCompactSourceData
end Step18Prep
