import XuGap.ActualCommonRNOriginalHeatOdd
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hBand:∀ j,Commute F.grade.sign (S.resolution.band j))
 (hHeat:∀ t:ℝ,0<t→Commute F.grade.sign (S.read (originalWordHeatSymbol851 t)))
include hBand hM hHeat in
theorem actualRNOriginalPhysicalHeatOdd (i:ι) (hi:F.parity i=true) (t:ℝ) (ht:0<t):
    F.grade.sign*(M i).matrix t= -((M i).matrix t*F.grade.sign):=by
  apply actualRNOriginalOddHeat F.grade.sign hBand (M i) ?_ ?_ hHeat t ht
  · intro u v
    have hh:=ContinuousLinearMap.adjoint_inner_left F.grade.sign v u
    rwa [F.grade.hermitian] at hh
  · intro f hf v
    have hCore (v:S.resolution.smooth):originalU06CenterCore851 F.grade.sign hBand v=F.grade.core v:=Subtype.ext rfl
    have hh:=F.odd_even i f v
    change ((F.smear i f).act (F.grade.core v):H)=F.grade.output (F.parity i) ((F.smear i f).act v) at hh
    rw [hi,Grading.output,if_pos rfl,ContinuousLinearMap.neg_apply,hM i f] at hh
    apply Subtype.ext
    rw [hCore,hCore]
    exact hh
#print axioms actualRNOriginalPhysicalHeatOdd
end
end XuGap.NativeSchwartz
