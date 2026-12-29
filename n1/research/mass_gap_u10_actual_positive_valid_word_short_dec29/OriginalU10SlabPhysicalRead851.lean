import XuGap.OriginalU06HeatRestore851
import XuGap.ActualCommonRNBoundedSlabHeat
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
variable {H V X:Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
 (R:V→ₗ[ℂ]H) (TH:ℝ→Module.End ℂ V) (TX:Momentum→Module.End ℂ V)
 (hHeat:∀ r:ℝ,0≤r→∀ v:V,S.read (originalWordHeatSymbol851 r) (R v)=R (TH r v))
 (hMove:∀ y:Momentum,∀ v:V,S.move y (R v)=R (TX y v))
 (P:ℝ→V→V→ℂ) (hM:∀ t:ℝ,0<t→∀ u v:V,⟪R u,M.matrix t (R v)⟫_ℂ=P t u v)

/-- Literal Euclidean slab kernel, split off the positive symmetric
heat height r, from the very same M which produced the real-time field. -/
def originalU10SlabPointKernel851 (l r d:ℝ)(y:Momentum):H→L[ℂ]H:=
  S.read (originalWordHeatSymbol851 l)*S.move y*M.matrix r*S.move (-y)*
    S.read (originalWordHeatSymbol851 d)

theorem originalU10SlabMoveInner851 (y:Momentum)(u v:H):
    ⟪u,S.move y v⟫_ℂ=⟪S.move (-y) u,v⟫_ℂ:=by
  have hu:S.move y (S.move (-y) u)=u:=by
    rw [←ContinuousLinearMap.mul_apply,←S.move_add,add_neg_cancel,S.move_zero]
    rfl
  rw [←hu,S.move_pair]
  rw [hu]

include hHeat hMove hM in
theorem originalU10SlabPointRead851 (l r d:ℝ)(hl:0≤l)(hr:0<r)(hd:0≤d)
    (y:Momentum)(u v:V):
    ⟪R u,originalU10SlabPointKernel851 M l r d y (R v)⟫_ℂ=
      P r (TX (-y) (TH l u)) (TX (-y) (TH d v)):=by
  unfold originalU10SlabPointKernel851
  simp only [ContinuousLinearMap.mul_apply]
  rw [←originalU06Heat_self851 (S:=S) hl,originalU10SlabMoveInner851,
      hHeat l hl,hHeat d hd,hMove,hMove,hM r hr]

variable [MeasurableSpace X] (μ:Measure X) (f:X→ℂ)
 (l r d:X→ℝ)(y:X→Momentum)
 (hl:∀ x,0≤l x)(hr:∀ x,0<r x)(hd:∀ x,0≤d x)
 (O:H→L[ℂ]H) (A:Module.End ℂ V)
 (hPhys:∀ u v:H,⟪u,O v⟫_ℂ=∫ x,f x*⟪u,originalU10SlabPointKernel851 M (l x) (r x) (d x) (y x) v⟫_ℂ ∂μ)
 (hWord:∀ u v:V,⟪R u,R (A v)⟫_ℂ=∫ x,f x*P (r x) (TX (-y x) (TH (l x) u)) (TX (-y x) (TH (d x) v)) ∂μ)
include hHeat hMove hM hl hr hd hPhys hWord in
/-- Same physical symmetric heat-family source yields the raw OS slab
matrix equality. The original integrated point read and raw prepend
read are the only word-source inputs; no independent slab field. -/
theorem originalU10SlabPhysicalOSRead851 (u v:V):⟪R u,O (R v)⟫_ℂ=⟪R u,R (A v)⟫_ℂ:=by
  rw [hPhys,hWord]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [originalU10SlabPointRead851 M R TH TX hHeat hMove P hM (l x) (r x) (d x) (hl x) (hr x) (hd x)]
#print axioms originalU10SlabMoveInner851
#print axioms originalU10SlabPointRead851
#print axioms originalU10SlabPhysicalOSRead851
end
end XuGap.NativeSchwartz
