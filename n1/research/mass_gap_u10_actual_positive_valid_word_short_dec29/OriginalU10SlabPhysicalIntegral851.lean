import XuGap.OriginalU10SlabKernelCont851
import XuGap.OriginalU10SlabIntegral851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped NNReal InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
 (r0:ℝ) (h0:0<r0)
 (l s d:Momentum→ℝ≥0) (y:Momentum→Momentum)
 (hl:Continuous l) (hs:Continuous s) (hd:Continuous d) (hy:Continuous y)
 (f:Momentum→ℂ) (hf:Continuous f) (hfc:HasCompactSupport f)
include h0 hl hs hd hy hf hfc in
omit [CompleteSpace H] in
theorem originalU10SlabPhysicalIntegrable851 (v:H):
    Integrable (fun x=>f x • originalU10SlabPointKernel851 M (l x) (r0+s x) (d x) (y x) v) volume:=by
  exact (hf.smul (originalU10SlabKernelCont851 M r0 h0 l s d y hl hs hd hy v)).integrable_of_hasCompactSupport hfc.smul_right

include h0 hl hs hd hy hf hfc in
/-- The actual bounded original positive-time slab, retaining the same
physical field heat matrix and true translations. Fixed height r0 is a
lower support margin, not an independent heat prescription. -/
def originalU10SlabPhysicalIntegral851:H→L[ℂ]H:=
  originalU10SlabIntegral851 volume f
    (fun x=>originalU10SlabPointKernel851 M (l x) (r0+s x) (d x) (y x))
    (originalU10SlabPhysicalIntegrable851 M r0 h0 l s d y hl hs hd hy f hf hfc)
    ‖M.matrix r0‖ ((hf.integrable_of_hasCompactSupport hfc).norm.const_mul _)
    (Filter.Eventually.of_forall (originalU10SlabKernelBound851 M r0 h0 l s d y))
include h0 hl hs hd hy hf hfc in
theorem originalU10SlabPhysicalIntegral_read851 (u v:H):
    ⟪u,originalU10SlabPhysicalIntegral851 M r0 h0 l s d y hl hs hd hy f hf hfc v⟫_ℂ=
      ∫ x,f x*⟪u,originalU10SlabPointKernel851 M (l x) (r0+s x) (d x) (y x) v⟫_ℂ:=by
  exact originalU10SlabIntegral_read851 _ _ _ _ _ _ _ u v
#print axioms originalU10SlabPhysicalIntegrable851
#print axioms originalU10SlabPhysicalIntegral_read851
end
end XuGap.NativeSchwartz
