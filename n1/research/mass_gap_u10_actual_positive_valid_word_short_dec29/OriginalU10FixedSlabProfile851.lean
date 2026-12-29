import XuGap.OriginalU10SlabPhysicalIntegral851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped NNReal InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
 (r0 ε:ℝ) (h0:0<r0)
 (t:Momentum→ℝ) (y:Momentum→Momentum) (ht:Continuous t) (hy:Continuous y)
 (f:Momentum→ℂ) (hf:Continuous f) (hfc:HasCompactSupport f)
 (hMargin : ∀ x, f x ≠ 0 → r0 ≤ t x ∧ r0 ≤ ε - t x)
def originalU10SlabLeft851 (x:Momentum):ℝ≥0:=(t x-r0).toNNReal
def originalU10SlabRight851 (x:Momentum):ℝ≥0:=(ε-t x-r0).toNNReal
include ht in
theorem originalU10SlabLeftCont851:Continuous (originalU10SlabLeft851 r0 t):=by
  unfold originalU10SlabLeft851
  exact continuous_real_toNNReal.comp (ht.sub continuous_const)
include ht in
theorem originalU10SlabRightCont851:Continuous (originalU10SlabRight851 r0 ε t):=by
  unfold originalU10SlabRight851
  exact continuous_real_toNNReal.comp ((continuous_const.sub ht).sub continuous_const)

include h0 ht hy hf hfc in
/-- Actual Sectors (1a) slab at fixed support margin r0. The clamping
outside the profile support has no effect on the physical read. -/
def originalU10FixedSlab851:H→L[ℂ]H:=
  originalU10SlabPhysicalIntegral851 M r0 h0 (originalU10SlabLeft851 r0 t)
    (fun _=>0) (originalU10SlabRight851 r0 ε t) y
    (originalU10SlabLeftCont851 r0 t ht) continuous_const (originalU10SlabRightCont851 r0 ε t ht)
    hy f hf hfc
include h0 ht hy hf hfc hMargin in
theorem originalU10FixedSlab_read851 (u v:H):
    ⟪u,originalU10FixedSlab851 M r0 ε h0 t y ht hy f hf hfc v⟫_ℂ=
      ∫ x,f x*⟪u,originalU10SlabPointKernel851 M (t x-r0) r0 (ε-t x-r0) (y x) v⟫_ℂ ∂volume:=by
  unfold originalU10FixedSlab851
  rw [originalU10SlabPhysicalIntegral_read851]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx:f x=0
  · simp [hx]
  · have h:=hMargin x hx
    simp [originalU10SlabLeft851,originalU10SlabRight851,Real.toNNReal_of_nonneg (sub_nonneg.mpr h.1),
      Real.toNNReal_of_nonneg (sub_nonneg.mpr h.2)]
#print axioms originalU10FixedSlab_read851
end
end XuGap.NativeSchwartz
