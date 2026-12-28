import XuGap.ActualFaithfulScalarAnchors
noncomputable section
open MeasureTheory
open scoped ComplexConjugate SchwartzMap
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (Z:ContinuumSector S L ι)
  (A:ActualFreeFZAnchors Z.fields)
/-- Register the literal original FZ scalar and normalized unit as one
actual label each, rather than selecting independent field vectors. -/
def ActualFreeScalarAnchors.fromLabels
    (s l:ι) (hs:Z.fields.parity s=false) (hl:Z.fields.parity l=false)
    (hS:∀ f:OriginalRealCompactTest,(Z.fields.smear s f.val).act=(A.fz f).scalar)
    (hL:∀ f:OriginalRealCompactTest,(Z.fields.smear l f.val).act=(∫ x,f.val x) • 1):
    ActualFreeScalarAnchors Z A where
  scalar:=Finsupp.single s 1
  one:=Finsupp.single l 1
  scalar_odd_zero f:=by simp [actualFreePointSmear,Finsupp.linearCombination_single,hs]
  one_odd_zero f:=by simp [actualFreePointSmear,Finsupp.linearCombination_single,hl]
  scalar_read f:=by simp [actualFreePointSmear,Finsupp.linearCombination_single,hs,hS]
  one_read f:=by simp [actualFreePointSmear,Finsupp.linearCombination_single,hl,hL]
#print axioms XuGap.ActualFreeScalarAnchors.fromLabels
end XuGap
