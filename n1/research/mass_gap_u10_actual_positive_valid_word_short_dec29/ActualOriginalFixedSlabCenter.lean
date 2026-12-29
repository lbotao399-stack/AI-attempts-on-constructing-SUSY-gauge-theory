import XuGap.OriginalU10FixedSlabProfile851
import XuGap.ActualOriginalSlabCenterRead
noncomputable section
open Set MeasureTheory
namespace XuGap.NativeSchwartz
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [MeasurableSpace Λ] {S:JointSpectrum H}
 (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
 (i:ι)
 (r0 ε:ℝ) (h0:0<r0)
 (t:Momentum→ℝ) (y:Momentum→Momentum) (ht:Continuous t) (hy:Continuous y)
 (f:Momentum→ℂ) (hf:Continuous f) (hfc:HasCompactSupport f)
local notation "O" => originalU10FixedSlab851 (M i) r0 ε h0 t y ht hy f hf hfc
include hM hDense hGround hTrans P h0 ht hy hf hfc in
/-- Genuinely constructed fixed bounded original positive-time slab,
no independent O or weak-integral read. Clamp outside support, so
all physical kernel factors have globally nonnegative heat times. -/
theorem actualOriginalFixedSlabCenter (A:Set Λ) (hA:MeasurableSet A):
    Commute (p A) O:=by
  apply actualOriginalSlabCenterRead F M hM hDense hGround hTrans p P i volume f
    (fun x=>originalU10SlabLeft851 r0 t x) (fun _=>r0)
    (fun x=>originalU10SlabRight851 r0 ε t x) y
    (fun _=>NNReal.coe_nonneg _) (fun _=>h0) (fun _=>NNReal.coe_nonneg _) O ?_ A hA
  intro u v
  unfold originalU10FixedSlab851
  rw [originalU10SlabPhysicalIntegral_read851]
  apply integral_congr_ae
  filter_upwards [] with x
  simp
#print axioms actualOriginalFixedSlabCenter
end XuGap.NativeSchwartz
