import XuGap.OriginalU06ActualAdjoint851
import XuGap.LocalTransport

/-! Exact physical translation of the heat-derived full compact
field, without a pre-existing ContinuumSector or SUSY field family. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)

omit [CompleteSpace H] in
theorem originalU06Read_translate851 (x y:Momentum) (u v:S.resolution.smooth):
    originalU06Read851 M (x+y) (S.translate y u) (S.translate y v)=originalU06Read851 M x u v:=by
  have h (w:S.resolution.smooth):S.translate (-(x+y)) (S.translate y w)=S.translate (-x) w:=by
    apply Subtype.ext
    change S.move (-(x+y)) (S.move y w)=S.move (-x) w
    rw [←ContinuousLinearMap.mul_apply,←S.move_add]
    congr 2
    abel
  change originalU06Origin851 M (S.translate (-(x+y)) (S.translate y u))
    (S.translate (-(x+y)) (S.translate y v))=_
  rw [h,h]
  rfl

theorem originalU06ActualSmear_shift851 (x:Momentum) (f g:SpaceTest)
    (he:∀ y:Momentum,g (y+x)=f y) (v:S.resolution.smooth):
    originalU06ActualSmear851 M g (S.translate x v)=
      S.translate x (originalU06ActualSmear851 M f v):=by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro w
  rw [inner_sub_right,sub_eq_zero]
  let a:=S.translate (-x) w
  have hw:S.translate x a=w:=by simpa [a] using S.translate_back (-x) w
  rw [←hw]
  change _=⟪S.move x a,S.move x (originalU06ActualSmear851 M f v)⟫_ℂ
  rw [S.move_pair,originalU06ActualSmear_sample851,originalU06ActualSmear_sample851,
    ←integral_add_right_eq_self (fun y=>g y*(originalU06PointForm851 M).read y (S.translate x a) (S.translate x v)) x]
  apply integral_congr_ae
  filter_upwards with y
  rw [he]
  exact congrArg (fun z:ℂ=>f y*z) (originalU06Read_translate851 M y x a v)

#print axioms XuGap.NativeSchwartz.originalU06Read_translate851
#print axioms XuGap.NativeSchwartz.originalU06ActualSmear_shift851
end XuGap.NativeSchwartz
