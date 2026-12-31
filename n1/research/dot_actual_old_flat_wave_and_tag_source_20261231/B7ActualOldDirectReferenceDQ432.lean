import ActualFirstProtectedReferenceDQ432
import Step05ActualFirstProtectedNormalizedMeanUnit432
import OriginalActualReplicaPlaquette851

/-! Literal ORIGINAL ordinary old direct copied-field predictor
and nonflat dQ. The generic actual frame/connector routines
happen to have been implemented under the first-step namespace,
but here their native input is exactly the old single N-grid.
No hard-two MID, no independent coarse half derivative. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualPredictorTrueMean851
open scoped BigOperators Matrix
variable (N:ℕ+) {M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- The true ordinary stored copied field from actual coarse
physical V. On each internal centered-cell fine link it is
identity, on a crossing the actual coarse link. Native seam
handled by original centeredReplica. -/
def actualOldOrdinaryCopiedField432 (L:ℕ)(V:Config M.val):Config N.val:=
  centeredReplica L V

abbrev ActualOldDirectCol432:=Link N.val×Fin 3

/-- Literal ordinary direct left tangent in one physical stored
positive link/color coordinate; no hard-half transport. -/
def actualOldDirectFrameInput432 (q:ActualOldDirectCol432 N):
    ActualFrameInput N.val:=
  fun e=>if e=q then 1 else 0

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

/-- Reuse the true generic rooted finite patch record. This
record type has native Site N arguments only, not a hard-two
fine link. Its actual zL,zR stationary root and same sampled
group connectors are the genuine minimizing branch data. -/
def actualOldDirectReferencePredictorMatrix432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):Mat2:=
  actualFirstProtectedNormalizedMean432
    (actualFirstProtectedConnectorMean432 Ubar D.rootL D.rootR D.lift D.σL D.σR
      0 D.zL D.zR D.r0 L J D.axis D.member)

def actualOldDirectReferencePredictorGerm432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (q:ActualOldDirectCol432 N)(t:ℝ):Mat2:=
  let b:=actualOldDirectFrameInput432 N q
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let vL:=actualFirstReferenceFrameVelocity432 N Ubar WL D.zL b
  let vR:=actualFirstReferenceFrameVelocity432 N Ubar WR D.zR b
  actualFirstProtectedNormalizedMean432
    (actualFirstProtectedConnectorMean432 Ubar D.rootL D.rootR D.lift D.σL D.σR
      (t • b) (D.zL+t • vL) (D.zR+t • vR) D.r0 L J D.axis D.member)

def actualOldDirectReferenceDQValue432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (a:Fin 3)(q:ActualOldDirectCol432 N):ℝ:=
  colorCoeff
    (deriv (actualOldDirectReferencePredictorGerm432 N Ubar D q) 0*
      star (actualOldDirectReferencePredictorMatrix432 N Ubar D)) a

/-- The full numerical dependency of this direct dQ includes
true frame/end connector reads. Actual competing selection,
priority, negative and eligibility reads remain separately
registered in the complete physical guard support. -/
def actualOldDirectReferenceDQReads432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):Finset (Link N.val):=
  actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis

theorem actualOldDirectFrameInputOutside432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)
    (hq:q.1∉actualOldDirectReferenceDQReads432 N D):
    ∀e∈actualOldDirectReferenceDQReads432 N D,∀c,actualOldDirectFrameInput432 N q (e,c)=0:=by
  intro e he c
  have hne:(e,c)≠q:=fun h=>hq (by simpa [←congrArg Prod.fst h] using he)
  simp [actualOldDirectFrameInput432,hne]

theorem actualOldDirectReferenceDQValueOutside432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (a:Fin 3)(q:ActualOldDirectCol432 N)
    (hq:q.1∉actualOldDirectReferenceDQReads432 N D):
    actualOldDirectReferenceDQValue432 N Ubar D a q=0:=by
  classical
  let b:=actualOldDirectFrameInput432 N q
  have hb:=actualOldDirectFrameInputOutside432 N D q hq
  have hbL:∀e∈actualFrameFullReadLinks (actualOrderedFrameTable D.rootL D.lift D.σL),
      ∀c,b (e,c)=0:=by
    intro e he c
    exact hb e (Finset.mem_union_left _ (Finset.mem_union_left _
      (actualFirstChosenFrameReads_subset432 D.rootL D.lift D.σL he))) c
  have hbR:∀e∈actualFrameFullReadLinks (actualOrderedFrameTable D.rootR D.lift D.σR),
      ∀c,b (e,c)=0:=by
    intro e he c
    exact hb e (Finset.mem_union_left _ (Finset.mem_union_right _
      (actualFirstChosenFrameReads_subset432 D.rootR D.lift D.σR he))) c
  have hL:=actualFirstReferenceFrameVelocityOutside432 N Ubar
    (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b hbL
  have hR:=actualFirstReferenceFrameVelocityOutside432 N Ubar
    (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b hbR
  have hconst:(actualOldDirectReferencePredictorGerm432 N Ubar D q)=
      fun _=>actualOldDirectReferencePredictorMatrix432 N Ubar D:=by
    funext t
    dsimp [actualOldDirectReferencePredictorGerm432,actualOldDirectReferencePredictorMatrix432,b]
      at hL hR ⊢
    rw [hL,hR]
    simp only [smul_zero,add_zero]
    congr 1
    apply actualFirstProtectedConnectorMeanReadEq432
    · intro d e he c
      simp [hb e (Finset.mem_union_left _ (Finset.mem_union_left _
        (actualAllOrderPreliminaryLinkMem D.rootL D.lift (D.member d) D.σL e he))) c]
    · intro d e he c
      rw [actualReverseRouteReadList] at he
      have hf:=actualAllOrderPreliminaryLinkMem D.rootR D.lift (D.member d) D.σR e
        (by simpa using he)
      simp [hb e (Finset.mem_union_left _ (Finset.mem_union_right _ hf)) c]
    · intro d e he c
      simp [hb e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d,Finset.mem_univ _,List.mem_toFinset.mpr he⟩)) c]
  unfold actualOldDirectReferenceDQValue432
  rw [hconst]
  simp <;> fin_cases a <;> simp [colorCoeff]

def actualOldDirectReferenceConnectorGroup432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (d:ActualFirstVariableOffsetChoice L J):SU2:=
  actualFirstProtectedConnectorGroup432 Ubar D.rootL D.rootR D.lift D.σL D.σR
    0 D.zL D.zR D.r0 L J D.axis D.member d

/-- Exact physical unit witness on the same genuine nonzero
normalized group mean of the old copied input. -/
theorem actualOldDirectReferencePredictorUnit432
    (Ubar:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hz:actualAvg (actualOldDirectReferenceConnectorGroup432 N Ubar D)
      (fun _=>(1:ℝ)/(L:ℝ)^(4*J))≠0):
    ∃u:Paper.SU2,u.val=actualOldDirectReferencePredictorMatrix432 N Ubar D:=by
  let X:=actualOldDirectReferenceConnectorGroup432 N Ubar D
  let w:=fun _:ActualFirstVariableOffsetChoice L J=>(1:ℝ)/(L:ℝ)^(4*J)
  have hg:=actualFirstProtectedNormalizedGroupWitness432 X w hz
  unfold actualOldDirectReferencePredictorMatrix432
  rw [actualFirstProtectedConnectorGroupMeanMatrix432]
  obtain ⟨u,hu⟩:=hg
  refine ⟨u,?_⟩
  rw [hu]
  congr 1
  simp only [X,w,actualOldDirectReferenceConnectorGroup432,Finset.smul_sum]
  push_cast
  rfl

end Step17Source.Occupied.Marked
