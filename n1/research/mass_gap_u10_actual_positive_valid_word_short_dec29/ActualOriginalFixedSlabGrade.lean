import XuGap.OriginalU10FixedSlabProfile851
import XuGap.ActualOriginalSlabGradeRead
noncomputable section
open Set MeasureTheory
namespace XuGap.NativeSchwartz
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H}
 (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hU:∀ x,Commute F.grade.sign (S.U x))
 (i:ι) (hi:F.parity i=true)
 (r0 ε:ℝ) (h0:0<r0)
 (t:Momentum→ℝ) (y:Momentum→Momentum) (ht:Continuous t) (hy:Continuous y)
 (f:Momentum→ℂ) (hf:Continuous f) (hfc:HasCompactSupport f)
local notation "O" => originalU10FixedSlab851 (M i) r0 ε h0 t y ht hy f hf hfc
include hM hU hi h0 ht hy hf hfc in
/-- Genuinely constructed fixed bounded original positive-time slab,
no independent O or weak-integral read. Clamp outside support, so
all physical kernel factors have globally nonnegative heat times. -/
theorem actualOriginalFixedSlabGrade:
    F.grade.sign*O= -(O*F.grade.sign):=by
  apply actualOriginalSlabGradeRead F M hM hU i hi volume f
    (fun x=>originalU10SlabLeft851 r0 t x) (fun _=>r0)
    (fun x=>originalU10SlabRight851 r0 ε t x) y
    (fun _=>NNReal.coe_nonneg _) (fun _=>h0) (fun _=>NNReal.coe_nonneg _) O
  intro u v
  unfold originalU10FixedSlab851
  rw [originalU10SlabPhysicalIntegral_read851]
  apply integral_congr_ae
  filter_upwards [] with x
  simp
#print axioms actualOriginalFixedSlabGrade
end XuGap.NativeSchwartz
