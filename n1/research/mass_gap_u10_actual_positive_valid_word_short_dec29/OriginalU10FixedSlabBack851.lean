import XuGap.OriginalU10SlabAdjointPair851
import XuGap.OriginalU10FixedSlabProfile851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped NNReal InnerProductSpace ComplexConjugate
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (i:ι) (r0 ε:ℝ) (h0:0<r0)
 (t:Momentum→ℝ) (y:Momentum→Momentum) (ht:Continuous t) (hy:Continuous y)
 (f:Momentum→ℂ) (hf:Continuous f) (hfc:HasCompactSupport f)
include hfc in
theorem originalU10SlabConjSupport851:
    HasCompactSupport (fun x=>conj (f x)):=by
  rw [hasCompactSupport_iff_eventuallyEq] at hfc ⊢
  exact hfc.mono (fun x hx=>by simp [hx])
/-- Original reflected positive-time slab, parameterized by the same
profile x with physical Euclidean time epsilon-t and conjugate label
and weight. No separate slab or adjusted coefficient. -/
def originalU10FixedSlabBack851:H→L[ℂ]H:=
  originalU10SlabPhysicalIntegral851 (M (F.conjugate i)) r0 h0
    (originalU10SlabRight851 r0 ε t) (fun _=>0) (originalU10SlabLeft851 r0 t) y
    (originalU10SlabRightCont851 r0 ε t ht) continuous_const (originalU10SlabLeftCont851 r0 t ht)
    hy (fun x=>conj (f x)) (Complex.continuous_conj.comp hf) (originalU10SlabConjSupport851 f hfc)
include hM in
/-- On the exact same point heat family, reflected slab is literally
the Hilbert adjoint. This removes an independent reflected O input. -/
theorem originalU10FixedSlab_back851:
    ContinuousLinearMap.adjoint (originalU10FixedSlab851 (M i) r0 ε h0 t y ht hy f hf hfc)
      =originalU10FixedSlabBack851 F M i r0 ε h0 t y ht hy f hf hfc:=by
  let L:=originalU10SlabLeft851 r0 t
  let D:=originalU10SlabRight851 r0 ε t
  apply originalU10SlabAdjointPair851 F M hM volume f i (fun x=>(L x:ℝ)) (fun _=>r0) (fun x=>(D x:ℝ)) y
    (fun x=>(L x).property) (fun _=>h0) (fun x=>(D x).property)
  · intro u v
    unfold originalU10FixedSlab851
    rw [originalU10SlabPhysicalIntegral_read851]
    simp [L,D]
  · intro u v
    unfold originalU10FixedSlabBack851
    rw [originalU10SlabPhysicalIntegral_read851]
    simp [L,D]
#print axioms originalU10FixedSlab_back851
end
end XuGap.NativeSchwartz
