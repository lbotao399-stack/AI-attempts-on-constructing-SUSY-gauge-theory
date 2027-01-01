import B7ActualOldAuthorPhysicalGroupHaar432
import OriginalActualNativeCurvatureChord851

/-! Exact scalar normalization for the actual subgroup:
normalized author defining HS chord, old native chord and Wilson price. -/
noncomputable section
open scoped Matrix.Norms.Frobenius
namespace B7ActualOldAuthorPhysicalGroup
open XuGap.ActualNativeCurvatureChord851

theorem author_chord (u:Old) :
    YM.CF.SU.group.chord (groupEquiv u)=chord u := by
  have h0 : 0≤YM.CF.SU.group.chord (groupEquiv u) := by
    unfold YM.Gauge.chord
    positivity
  have h1 : 0≤chord u := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ h0 h1).mp
  rw [YM.Gauge.chord_price,chord_sq]
  unfold YM.Gauge.price
  change 2*(1-(XuGap.ActualSU2HaarU01.mat u).trace.re/2)=_
  rw [←traceReal_eq u]
  change 2*(1-(XuGap.ActualSU2HaarU01.mat u).trace.re/2)=2-(XuGap.ActualSU2HaarU01.mat u).trace.re
  ring

theorem author_price (u:Old) :
    YM.CF.SU.group.price (groupEquiv u)=chord u^2/2 := by
  have h := YM.Gauge.chord_price YM.CF.SU.group (groupEquiv u)
  rw [author_chord] at h
  linarith

end B7ActualOldAuthorPhysicalGroup
