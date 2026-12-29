import XuGap.OriginalU06RNContinuumFromHeat851
import XuGap.OriginalU11CompactPointWard851
import XuGap.ActualDiagonalCompactEquality
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (C:H→L[ℂ]H)
 (hBand:∀ j,Commute C (S.resolution.band j))

def originalU06CenterCore851 : Module.End ℂ S.resolution.smooth :=
  (C.toLinearMap.comp S.resolution.smooth.subtype).codRestrict _ (actualRNGrade_preserves S.resolution C hBand)

variable (M:OriginalU06HeatFamily851 S)
  (hSelf:∀ u v:H,⟪C u,v⟫_ℂ=⟪u,C v⟫_ℂ)
  (hField:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ v:S.resolution.smooth,
    originalU06ActualSmear851 M f (originalU06CenterCore851 C hBand v)=
      originalU06CenterCore851 C hBand (originalU06ActualSmear851 M f v))
include hSelf hField in
theorem originalU06CenterPoint851 (x:Momentum) (u v:S.resolution.smooth):
    originalU06Read851 M x (originalU06CenterCore851 C hBand u) v=
      originalU06Read851 M x u (originalU06CenterCore851 C hBand v) := by
  apply actualDiagonalCompact_equal
    (fun x=>originalU06Read851 M x (originalU06CenterCore851 C hBand u) v)
    (fun x=>originalU06Read851 M x u (originalU06CenterCore851 C hBand v))
    (originalU06Read_cont851 M _ _) (originalU06Read_cont851 M _ _) _ _ x
  · intro f hf
    have h1:=originalU06ActualSmear_sample851 M f (originalU06CenterCore851 C hBand u) v
    have h2:=originalU06ActualSmear_sample851 M f u (originalU06CenterCore851 C hBand v)
    change _=∫ x,f x*originalU06Read851 M x (originalU06CenterCore851 C hBand u) v at h1
    change _=∫ x,f x*originalU06Read851 M x u (originalU06CenterCore851 C hBand v) at h2
    rw [←h1,←h2,hField f hf]
    exact hSelf _ _
  · intro f hf
    exact ⟨originalU11PointRead_integrable851 S M f _ _,originalU11PointRead_integrable851 S M f _ _⟩

variable (hHeat:∀ t:ℝ,0<t→Commute C (S.read (originalWordHeatSymbol851 t)))
include hSelf hField hHeat in
theorem originalU06CenterHeat851 (t:ℝ) (ht:0<t):Commute C (M.matrix t) := by
  ext v
  have h (w:H):originalWordHeatMap851 S ht (C w)=
      originalU06CenterCore851 C hBand (originalWordHeatMap851 S ht w) := by
    apply Subtype.ext
    change S.read (originalWordHeatSymbol851 t) (C w)=C (S.read (originalWordHeatSymbol851 t) w)
    exact congrArg (fun A:H→L[ℂ]H=>A w) (hHeat t ht).eq.symm
  have hh (u:H):⟪u,C (M.matrix t v)⟫_ℂ=⟪u,M.matrix t (C v)⟫_ℂ := by
    rw [←hSelf,←originalU06Origin_heat851 M ht (C u) v,←originalU06Origin_heat851 M ht u (C v),
      h,h,←originalU06Read_zero851 M,←originalU06Read_zero851 M]
    exact originalU06CenterPoint851 C hBand M hSelf hField 0 _ _
  change C (M.matrix t v)=M.matrix t (C v)
  apply sub_eq_zero.mp
  have hz:=hh (C (M.matrix t v)-M.matrix t (C v))
  rw [←sub_eq_zero,←inner_sub_right] at hz
  exact inner_self_eq_zero.mp hz

#print axioms originalU06CenterPoint851
#print axioms originalU06CenterHeat851
end
end XuGap.NativeSchwartz
