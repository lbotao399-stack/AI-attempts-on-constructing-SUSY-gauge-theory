import ActualEmittedRetainedCoarseJan02
import ActualEmittedCrossTraceGaussianJan02

/-! Cross-primary original reconstructed raw link at two
different full actual active sets, compared on the one
common retained physical trace. No equality of unqueried
coordinates, masks or outer fields. Source candidate. -/
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I J R:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Fintype R]
variable (w:Windows I (Link n×Fin 3))(v:Windows J (Link n×Fin 3))
variable (A A':Rows (Link n×Fin 3) R)(g:ℝ)
variable (z:I→ℝ)(z':J→ℝ)
variable (Q:Finset (Link n))

/-- Complete location presence for each queried physical
color is identical. Any active coordinate at that link is
in the original local trace; elsewhere active sets can
differ arbitrarily, including their total cardinality. -/
theorem actualCrossTraceHeldCoordinateLocalJan02
    (hmask:∀e∈Q,∀c:Fin 3,(∃i,w.loc i=(e,c))↔(∃j,v.loc j=(e,c)))
    (hmean:∀i j,w.loc i=v.loc j→(w.loc i).1∈Q→w.mean A i=v.mean A' j)
    (hz:∀i j,w.loc i=v.loc j→(w.loc i).1∈Q→z i=z' j)
    (e:Link n)(he:e∈Q)(c:Fin 3):
    actualHeldCoordinate w A g z (e,c)=actualHeldCoordinate v A' g z' (e,c):=by
  unfold actualHeldCoordinate
  by_cases hi:∃i,w.loc i=(e,c)
  · have hj:∃j,v.loc j=(e,c):=(hmask e he c).mp hi
    rw [dif_pos hi,dif_pos hj]
    have hl:w.loc (Classical.choose hi)=v.loc (Classical.choose hj):=
      (Classical.choose_spec hi).trans (Classical.choose_spec hj).symm
    have hQ:(w.loc (Classical.choose hi)).1∈Q:=by rw [Classical.choose_spec hi]; exact he
    rw [hmean _ _ hl hQ,hz _ _ hl hQ]
  · have hj:¬∃j,v.loc j=(e,c):=fun hj=>hi ((hmask e he c).mpr hj)
    rw [dif_neg hi,dif_neg hj]

/-- Actual original replica value on all nonfrozen crossed
arguments is identical by retained coarse H closure. Frozen
arguments instead compare the same actual local raw Haar
argument/repair source; no replacement by Ubar. -/
theorem actualCrossTraceHeldNativeRawLocalJan02
    (hmask:∀e∈Q,∀c:Fin 3,(∃i,w.loc i=(e,c))↔(∃j,v.loc j=(e,c)))
    (hmean:∀i j,w.loc i=v.loc j→(w.loc i).1∈Q→w.mean A i=v.mean A' j)
    (hz:∀i j,w.loc i=v.loc j→(w.loc i).1∈Q→z i=z' j)
    (L:ℕ)(V V':Config m)(UF UF':Config n)(frozen frozen':Link n→Bool)
    (hfrozen:∀e∈Q,frozen e=frozen' e)
    (hUF:∀e∈Q,frozen e=true→UF e=UF' e)
    (hV:∀e∈Q,frozen e=false→
      centeredReplica L V e=centeredReplica L V' e)
    (e:Link n)(he:e∈Q):
    actualHeldNativeField w A g (centeredReplica L V) UF frozen z e=
      actualHeldNativeField v A' g (centeredReplica L V') UF' frozen' z' e:=by
  unfold actualHeldNativeField
  rw [←hfrozen e he]
  by_cases hf:frozen e=true
  · simp [hf,hUF e he hf]
  · have hf':frozen e=false:=Bool.eq_false_iff.mpr hf
    rw [if_neg hf,if_neg hf,hV e he hf']
    congr 1
    apply congrArg actualFrameExpGroup
    funext c
    exact actualCrossTraceHeldCoordinateLocalJan02 w v A A' g z z' Q hmask hmean hz e he c

end
end Step17Source.Occupied.HardTwo
