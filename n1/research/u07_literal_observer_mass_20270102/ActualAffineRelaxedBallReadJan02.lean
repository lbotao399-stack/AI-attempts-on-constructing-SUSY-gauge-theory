import ActualEmittedWindowClosureJan02
import ActualOldRegisteredSelectorStructuralReads432

/-! Literal relaxed candidate-ball reads are already contained
in the original affine source packet. This binds actual all-channel
own-window inclusion, not a newly enlarged Gaussian marginal.
Source candidate, not replayed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
variable {N M:ℕ+}{I J Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(R:ℕ)(sites:Seed→Finset (NativeSite M.val))
  (r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)
variable (w:Windows J (Link N.val×Fin 3))
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>ActualOldFineCol432 N.val
local notation "CC0"=>CC (RegisteredFace M.val)
local notation "AP"=>ActualOldAffineReadPacket432 N M

/-- Every literal relaxed test face contributes its full four raw
stored links to the original carry read, even on a passing branch
and even if the actual transport coefficient vanishes. -/
theorem actualAffineCarryPotentialFaceReadJan02(q:CC0)(hmode:q.2.1≠0)
    (p:RegisteredFace M.val)
    (hp:p∈actualOldSelectorPotentialFaces432 tc rsel q.1)
    (e:Link M.val)(he:e∈actualOldRegisteredFaceReads432 p):
    e∈(actualOldCarryRead432 (n:=N.val) (R/step.L) tc rsel q).coarse:=by
  classical
  unfold actualOldCarryRead432
  rw [if_neg hmode]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,he⟩)

/-- The direct carry face, including mode zero where no relaxed
test is needed, is present through the actual coarse E or
explicit direct-face read. Mode one raw curvature is represented
by the actual possible q'=q path; the relaxed potential face
proof applies when tc<2 since the self distance is zero. -/
theorem actualAffineCarryDirectModeZeroReadJan02(q:CC0)(hmode:q.2.1=0)
    (e:Link M.val)(he:e∈actualOldRegisteredFaceReads432 q.1):
    e∈(actualOldCarryRead432 (n:=N.val) (R/step.L) tc rsel q).coarse:=by
  classical
  unfold actualOldCarryRead432
  rw [if_pos hmode]
  exact Finset.mem_union_right _ he

/-- Literal signed pull candidate read. Its outer M selection is
the original structural possible predicate, not a nonzero test.
The complete offset packet records it as RAW held coarse V. -/
theorem actualAffineCarryReadInOffsetJan02(a:Row)(q:CC0)
    (hq:actualOldMStructural432 step R a.2 q)
    (e:Link M.val)
    (he:e∈(actualOldCarryRead432 (n:=N.val) (R/step.L) tc rsel q).coarse):
    actualOldOrdinarySignedNativeStored432 cutC a.1 e∈
      (actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R tc rsel a).held:=by
  classical
  unfold actualOldAffineOffsetRead432
  apply Finset.mem_image.mpr
  refine ⟨e,?_,rfl⟩
  apply Finset.mem_union_right
  unfold actualOldPullRead432 actualOldReadBiUnion432
  exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,
    Finset.mem_union_right _ he⟩

/-- The same selected row contributes its whole f offset to
every incident physical column's own window. Full L read
closure is retained independently; this proof does not
put a new active random coordinate into Used. -/
theorem actualAffineOffsetReadInFullColumnJan02
    (a:Row)(j:Col)(q:Col)
    (hj:j∈actualOldAffineColumnWindowRoster432 w q)
    (ha:actualOldAffineRowSelected432 T R sites r tree a=true)
    (hjA:j∈actualOldAffineActivePotential432 T R sites r tree a)
    (e:Link M.val)
    (he:e∈(actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R tc rsel a).held):
    e∈(actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w q).held:=by
  classical
  have hF:e∈(actualOldAffineFRead432 T cutC R sites r tree tc rsel a).held:=by
    unfold actualOldAffineFRead432
    exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  have hP:e∈(actualOldAffineWindowPrimitive432 T cutC R sites r tree tc rsel j).held:=by
    unfold actualOldAffineWindowPrimitive432 actualOldAffineColumnPrimitiveRead432 actualOldAffinePacketBiUnion432
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨ha,hjA⟩⟩,
      Finset.mem_union_left _ hF⟩
  unfold actualOldAffineColumnFullCurrent432 actualOldCurrentReadPacketUnion432
    actualOldAffinePacketCurrent432 actualOldAffinePacketBiUnion432
  exact Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,hP⟩))

/-- Explicit real physical selector-ball edge in the actual
same local window packet, before final graph. -/
theorem actualAffineRelaxedBallInFullColumnJan02
    (a:Row)(j:Col)(u:Col)(q:CC0)(hmode:q.2.1≠0)
    (hj:j∈actualOldAffineColumnWindowRoster432 w u)
    (ha:actualOldAffineRowSelected432 T R sites r tree a=true)
    (hjA:j∈actualOldAffineActivePotential432 T R sites r tree a)
    (hq:actualOldMStructural432 step R a.2 q)
    (p:RegisteredFace M.val)(hp:p∈actualOldSelectorPotentialFaces432 tc rsel q.1)
    (e:Link M.val)(he:e∈actualOldRegisteredFaceReads432 p):
    actualOldOrdinarySignedNativeStored432 cutC a.1 e∈
      (actualOldAffineColumnFullCurrent432 T cutC R sites r tree tc rsel w u).held:=by
  apply actualAffineOffsetReadInFullColumnJan02 T cutC R sites r tree tc rsel w a j u hj ha hjA
  apply actualAffineCarryReadInOffsetJan02 cutC R tc rsel a q hq
  exact actualAffineCarryPotentialFaceReadJan02 (N:=N) (step:=step) R tc rsel q hmode p hp e he

end
end Step17Source.Occupied.Marked
