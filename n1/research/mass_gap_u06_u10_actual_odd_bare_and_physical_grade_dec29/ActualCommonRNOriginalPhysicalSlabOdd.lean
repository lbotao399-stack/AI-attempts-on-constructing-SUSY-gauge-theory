import XuGap.ActualCommonRNOriginalPhysicalHeatOdd
import XuGap.ActualCommonRNOriginalSlabParity
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
variable {H ι X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hBand:∀ j,Commute F.grade.sign (S.resolution.band j))
 (hHeat:∀ t:ℝ,0<t→Commute F.grade.sign (S.read (originalWordHeatSymbol851 t)))
 [MeasurableSpace X] (μ:Measure X)
 (i:ι) (hi:F.parity i=true)
 (t:X→ℝ) (ht:∀ x,0<t x)
 (a d:X→H→L[ℂ]H) (ha:∀ x,Commute F.grade.sign (a x))
 (hd:∀ x,Commute F.grade.sign (d x))
 (O:H→L[ℂ]H) (f:X→ℂ)
 (hRead:∀ u v:H,⟪u,O v⟫_ℂ=∫ x,f x*⟪u,(a x*(M i).matrix (t x)*d x) v⟫_ℂ ∂μ)
include hM hBand hHeat hi ht ha hd hRead in
/-- The original positive-time slab's odd grading follows from the actual
original homogeneous local field, its symmetric heat kernel and the
literal scalar read with outer heat/translation factors. -/
theorem actualRNOriginalPhysicalSlabOdd:
    F.grade.sign*O= -(O*F.grade.sign):=by
  apply actualRNOriginalOddWeakSlab F.grade.sign μ O (fun x=>a x*(M i).matrix (t x)*d x) f ?_ ?_ hRead
  · intro u v
    have hh:=ContinuousLinearMap.adjoint_inner_left F.grade.sign v u
    rwa [F.grade.hermitian] at hh
  · intro x
    exact actualRNOriginalOddSandwich F.grade.sign (a x) ((M i).matrix (t x)) (d x) (ha x) (hd x)
      (actualRNOriginalPhysicalHeatOdd F M hM hBand hHeat i hi (t x) (ht x))
#print axioms actualRNOriginalPhysicalSlabOdd
end
end XuGap.NativeSchwartz
