import ActualCorrectedProtectedPostAnalyticJan02
import Step05ActualHeldCompletionNested432

/-! Same actual radial short post worker on a complete local
restriction of a full held chart. This is deterministic
completion agreement; no second Gaussian sample or normalization. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {N M:ℕ+}{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A B:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (h:ActualOldOccupiedShortAxialHull432 N M)(L:ℕ)(V:Config M.val)
variable (z:A.used→ℝ)(z':B.used→ℝ)

theorem actualExplicitPostHeldAReadEqJan02
    (hw:A.w=B.w)(hrows:A.rows=B.rows)(hy:A.y=B.y)
    (hcomp:∀i:I,(A.w.loc i).1∈h.fine→
      actualHeldCompletion A.used z A.unused i=actualHeldCompletion B.used z' B.unused i)
    (e:Link N.val)(he:e∈h.fine)(c:Fin 3):
    actualCOuterHeldA A z (e,c)=actualCOuterHeldA B z' (e,c):=by
  unfold actualCOuterHeldA
  rw [←hw,←hrows,←hy]
  by_cases hx:∃i,A.w.loc i=(e,c)
  · obtain ⟨i,hi⟩:=hx
    rw [←hi,actualHeldCoordinate_at,actualHeldCoordinate_at]
    rw [hcomp i (by rw [hi];exact he)]
  · simp [actualHeldCoordinate,hx]

theorem actualExplicitPostRadialFieldsReadEqJan02
    (hA:∀e∈h.fine,∀c,actualCOuterHeldA A z (e,c)=actualCOuterHeldA B z' (e,c))
    (s:ℝ):
    actualCorrectedPostRadialFineJan02 A h L V z s=
      actualCorrectedPostRadialFineJan02 B h L V z' s:=by
  funext e
  unfold actualCorrectedPostRadialFineJan02
  congr 1
  funext c
  by_cases he:e∈h.fine
  · simp only [if_pos he]
    unfold actualCOuterRotatedFineA
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [hA e he d]
  · simp [he]

theorem actualExplicitPostOuterProfileReadEqJan02
    (hA:∀e∈h.fine,∀c,actualCOuterHeldA A z (e,c)=actualCOuterHeldA B z' (e,c))
    (χout:ℝ→ℝ)(rout:ℝ):
    actualCOuterProductDirect A h L V (actualCFreshOuterArguments h) χout rout z=
      actualCOuterProductDirect B h L V (actualCFreshOuterArguments h) χout rout z':=by
  classical
  unfold actualCOuterProductDirect
  split
  · congr 1
    apply List.map_congr_left
    intro a ha
    congr 2
    unfold actualCOuterArgumentNorm
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    cases a with
    | coarse e=>rfl
    | fine e=>
      have he:e∈h.fine:=by
        unfold actualCFreshOuterArguments at ha
        rcases List.mem_append.mp ha with ha|ha
        · simp at ha
        · obtain ⟨f,hf,hfe⟩:=List.mem_map.mp ha
          simpa [←hfe] using hf
      simp only [actualCOuterArgumentValue,actualCOuterRotatedFineA]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      rw [hA e he d]
  · rfl

/-- Same full chart, same deterministic physical z restricted
to the local actual class; unused completions may differ on
coordinates not read by a local protected numerical argument. -/
theorem actualExplicitPostHeldRestrictionReadEqJan02
    (hw:A.w=B.w)(hrows:A.rows=B.rows)(hy:A.y=B.y)(hsub:A.used⊆B.used)
    (hUsed:∀i:I,(A.w.loc i).1∈h.fine→i∈A.used)
    (zB:B.used→ℝ)(e:Link N.val)(he:e∈h.fine)(c:Fin 3):
    actualCOuterHeldA A (actualHeldRestriction432 A.used B.used hsub zB) (e,c)=
      actualCOuterHeldA B zB (e,c):=by
  apply actualExplicitPostHeldAReadEqJan02 A B h
    (actualHeldRestriction432 A.used B.used hsub zB) zB hw hrows hy _ e he c
  intro i hi
  have h1:=hUsed i hi
  simp [actualHeldCompletion,actualHeldRestriction432,h1,hsub h1]
end
end Step17Source.Occupied.Marked
