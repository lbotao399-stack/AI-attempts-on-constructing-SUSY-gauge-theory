import XuGap.ActualNativeCommonCoverQueryEquiv948
import XuGap.ActualStationaryInitialPhysicalHaar944

/-! Actual original product Haar reference on distinct physical link
queries induced by a common complete lifted path roster. Condition
on all held frame endpoints first: the supplied true left/right
multiplications may then be carried on the same retained coordinates.
This does not compare independently weighted histories. -/
namespace XuGap.ActualNativeCommonCoverPhysicalHaar948
open MeasureTheory
open XuGap.MagneticGrid
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryCommonLiftForward944
open XuGap.ActualNativeCommonCoverQueryEquiv948
open XuGap.ActualStationaryInitialPhysicalHaar944
open XuGap.ActualStationaryRawHaarGaugeChart944
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar Config Link linkMeasure)
variable {n m:ℕ} [NeZero n] [NeZero m] {X I:Type} [Fintype I]
noncomputable section

theorem actual_common_query_haar_read (r:FlatSite n)(q:FlatSite m)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hn:2*R<(n:ℤ))(hm:2*R<(m:ℤ))
    (x y:I→X)(s:I→Step)(hstep:∀ t,p (y t)=p (x t)+stepVector (s t))
    (g h:{a:Query n // a∈actualQuerySet r p x s}→SU2)
    (f f':({a:Query n // a∈actualQuerySet r p x s}→SU2)→ℂ)
    (hf:AEStronglyMeasurable f (Measure.pi fun _ :{a:Query n // a∈actualQuerySet r p x s}=>gaugeHaar))
    (hf':AEStronglyMeasurable f' (Measure.pi fun _ :{a:Query n // a∈actualQuerySet r p x s}=>gaugeHaar))
    (hchart:∀ V,f V=f' (gaugeEquiv g h V)):
    (∫ U:Config n,f (fun a=>U a.val) ∂linkMeasure n)=
      ∫ U:Config m,f' (fun a=>U ((actualCommonQueryEquiv r q p R hb hn hm x y s hstep) a).val) ∂linkMeasure m:=by
  exact originalPairedInitialHaar
    (fun a:Query n=>a∈actualQuerySet r p x s)
    (fun a:Query m=>a∈actualQuerySet q p x s)
    (Equiv.refl _) (actualCommonQueryEquiv r q p R hb hn hm x y s hstep)
    g h f f' hf hf' hchart

end
end XuGap.ActualNativeCommonCoverPhysicalHaar948

#print axioms XuGap.ActualNativeCommonCoverPhysicalHaar948.actual_common_query_haar_read
