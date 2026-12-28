import XuGap.ActualPhysicalCompactSmearSplit
import XuGap.ActualFreeFZAnchors
import XuGap.ActualFreeLabelClosure
import XuGap.MultipletChart
noncomputable section
open MeasureTheory
open scoped SchwartzMap InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (Z:ContinuumSector S L ι)
variable (K:ActualOperators8Labels Z.fields) (A:ActualFreeFZAnchors Z.fields)
  (L₀:ActualFreeLabelClosure Z.fields)
noncomputable def actualFaithfulRep (v:ActualFaithfulFieldSpace Z.fields K A):ι→₀ ℂ:=
  Classical.choose ((actualFreeRawPointMultiplet Z.fields K A).null.mkQ_surjective v)
theorem actualFaithfulRep_mk (v:ActualFaithfulFieldSpace Z.fields K A):
    (actualFreeRawPointMultiplet Z.fields K A).null.mkQ (actualFaithfulRep Z K A v)=v:=
  Classical.choose_spec ((actualFreeRawPointMultiplet Z.fields K A).null.mkQ_surjective v)
def actualFaithfulChart:MultipletChart Z (actualFaithfulPointMultiplet Z.fields K A) where
  test := actualChartTest
  label p v:=L₀.label p (actualFaithfulRep Z K A v)
  sample f hf p v:=by
    let w:=actualFaithfulRep Z K A v
    have he:(actualFreeRawPointMultiplet Z.fields K A).null.mkQ w=v:=actualFaithfulRep_mk Z K A v
    have hs (t:OriginalRealCompactTest):
        (actualFaithfulPointMultiplet Z.fields K A).smear t p v=
          (Z.fields.smear (L₀.label p w) t.val).act:=by
      rw [←he,actualFaithfulPointSmear_mk,L₀.read]
    rw [hs (actualChartTest f).1,hs (actualChartTest f).2,(actualChartTest_eq f hf).1,(actualChartTest_eq f hf).2]
    exact actualPhysicalCompactSmear_split Z (L₀.label p w) f hf
#print axioms XuGap.actualFaithfulRep_mk
#print axioms XuGap.actualFaithfulChart
end XuGap
