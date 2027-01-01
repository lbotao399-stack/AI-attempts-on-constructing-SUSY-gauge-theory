import OriginalActualFlaggedCorrectionFactorial851
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Exact original §12.2 regular-gas exclusion exponential for the
same selected physical coefficient labels. The omitted connected logarithm
is the restriction of the actual unrestricted sum to labels meeting
the original flagged support. Its exponential is counted once per
omitted coefficient, not once per intersected flag. -/
namespace XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site F R:Type}[Fintype F][Fintype R][DecidableEq Site]

def excludedLabels (B:F→Finset Site)(C:R→Finset Site):Finset R:=by
  classical exact Finset.univ.filter fun r=>∃f,¬Disjoint (B f) (C r)

def retainedLabels (B:F→Finset Site)(C:R→Finset Site):Finset R:=by
  classical exact Finset.univ.filter fun r=>∀f,Disjoint (B f) (C r)

theorem actualOmittedLogPartition (B:F→Finset Site)(C:R→Finset Site)(a:R→ℝ):
    (∑r:R,a r)=(∑r∈retainedLabels B C,a r)+(∑r∈excludedLabels B C,a r):=by
  classical
  have hd:Disjoint (retainedLabels B C) (excludedLabels B C):=by
    apply Finset.disjoint_left.mpr
    intro r hr he
    have h:∀f,Disjoint (B f) (C r):=(Finset.mem_filter.mp hr).2
    obtain ⟨f,hf⟩:=(Finset.mem_filter.mp he).2
    exact hf (h f)
  have hu:retainedLabels B C∪excludedLabels B C=Finset.univ:=by
    ext r
    simp only [Finset.mem_union,retainedLabels,excludedLabels,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    by_cases h:∀f,Disjoint (B f) (C r)
    · exact Or.inl h
    · exact Or.inr (not_forall.mp h)
  rw [←Finset.sum_union hd,hu]

theorem actualRetainedExponential (B:F→Finset Site)(C:R→Finset Site)(a:R→ℝ):
    Real.exp (∑r∈retainedLabels B C,a r)=
      Real.exp (∑r:R,a r)*Real.exp (-(∑r∈excludedLabels B C,a r)):=by
  rw [←Real.exp_add,actualOmittedLogPartition B C a]
  congr 1
  ring

theorem actualOmittedExponentialFactor (B:F→Finset Site)(C:R→Finset Site)(a:R→ℝ):
    Real.exp (-(∑r∈excludedLabels B C,a r))=
      ∏r∈excludedLabels B C,Real.exp (-a r):=by
  rw [←Finset.sum_neg_distrib,Real.exp_sum]

theorem actualExcludedMultiplicity (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)(r:R):
    letI:DecidableEq R:=Classical.decEq _
    omittedMultiplicity B C m r=if r∈excludedLabels B C then m r else 0:=by
  classical
  letI:DecidableEq R:=Classical.decEq _
  have h:r∈excludedLabels B C↔∃f,¬Disjoint (B f) (C r):=by simp [excludedLabels]
  by_cases he:∃f,¬Disjoint (B f) (C r)
  · have hr:=h.mpr he
    simp [omittedMultiplicity,he,hr]
  · have hr:¬r∈excludedLabels B C:=fun hr=>he (h.mp hr)
    simp [omittedMultiplicity,he,hr]

end
end XuGap.ActualFlaggedCorrectionOwner851
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualOmittedLogPartition
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualRetainedExponential
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualOmittedExponentialFactor
#print axioms XuGap.ActualFlaggedCorrectionOwner851.actualExcludedMultiplicity
