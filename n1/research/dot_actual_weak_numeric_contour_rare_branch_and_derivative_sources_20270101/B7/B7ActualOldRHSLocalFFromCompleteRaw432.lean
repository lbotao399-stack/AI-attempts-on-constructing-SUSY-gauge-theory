import ActualOldReversePopulatedGroupReference432
import B7ActualOldRHSXiPhysicalSample432
import B7ActualOldChronologicalOneUsedRawGroupRareProvenanceRHSDirectSymCompleteSclRead432

/-! Exact original two-grid direct RHS localF reentry:
a full physical numerical raw coefficient (the selected
sym+Scl terminal on one actual Used marginal) determines
its local observer by completion of genuinely unused outer
coordinates. The complete original read invariant, not a
new array fit, shows the choice irrelevant. Auxiliary ξ,
marks and site frames are retained as the SAME complete
sample; direct RHS priority variable unused only when the
actual coefficient does not query it. This constructs localF
before the outer repair/tree read and the second log.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualRepairInstructionOrbit851
open XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {TagA TagB Tree I J Out:Type}
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Tree][Nonempty Tree][Fintype I][Fintype J]
variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
 [DecidablePred p][DecidablePred r][DecidablePred q]
variable (rF rC:ℕ)
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local notation "Len"=>actualOldRHSCycleLenPair432 n m rF rC
local notation "Aux"=>ActualOldRHSAuxPair432 n m
local notation "X"=>ActualOldRHSFramePair432 n m
local notation "Whole"=>ActualOldReverseWholeRawSample432 m TagA TagB Tree I J
local notation "Observer"=>AuxObserver (Aux:=Aux)(G:=PhysicalSignedTagGroup)(X:=X) Len

/-- Complete only the genuinely unqueried outer tags/frozen Haar
coordinates. One sample, same retained values; this is proof-only
completion, never independent draws or a new reference law. -/
def actualOldRHSOuterRetainedCompletion432
    (a:{s:Site m//p s}→TagA)(b:{e:Link m//r e}→TagB)
    (k:{s:Site m//q s}→Tree)(UF:I→SU2):Whole:=
  ((fun s=>if hs:p s then a ⟨s,hs⟩ else Classical.choice ‹Nonempty TagA›,
    fun e=>if he:r e then b ⟨e,he⟩ else Classical.choice ‹Nonempty TagB›,
    fun s=>if hs:q s then k ⟨s,hs⟩ else Classical.choice ‹Nonempty Tree›),
   Sum.elim UF (fun _=>1))

/-- Real complete retained outer data equality in the
original physical reference. The ξ sample is retained as
a single auxiliary argument to both observers; no
component-priority sampler or replacement of its law. -/
def ActualOldRHSOuterRetainedAgreement432(ω ω':Whole):Prop:=
  (∀s:{s:Site m//p s},ω.1.1 s=ω'.1.1 s)∧
  (∀e:{e:Link m//r e},ω.1.2.1 e=ω'.1.2.1 e)∧
  (∀s:{s:Site m//q s},ω.1.2.2 s=ω'.1.2.2 s)∧
  (∀i:I,ω.2 (Sum.inl i)=ω'.2 (Sum.inl i))

theorem actualOldRHSOuterCompletionAgreement432(ω:Whole):
    ActualOldRHSOuterRetainedAgreement432 (p:=p)(r:=r)(q:=q) ω
      (actualOldRHSOuterRetainedCompletion432 (p:=p)(r:=r)(q:=q)
        (fun s=>ω.1.1 s) (fun e=>ω.1.2.1 e) (fun s=>ω.1.2.2 s)
        (ω.2∘Sum.inl)):=by
  refine ⟨?_,?_,?_,?_⟩
  · intro s;simp [actualOldRHSOuterRetainedCompletion432,s.property]
  · intro e;simp [actualOldRHSOuterRetainedCompletion432,e.property]
  · intro s;simp [actualOldRHSOuterRetainedCompletion432,s.property]
  · intro i;rfl

/-- Actual raw coefficient supplied by the same literal
direct RHS symmetric one-Used selected terminal for every
full outer sample and original auxiliary realization.
Full output is one true component and one cs. -/
variable (raw:Out→Whole→Observer)

def actualOldRHSLocalFfromCompleteRaw432(out:Out)
    (a:{s:Site m//p s}→TagA)(b:{e:Link m//r e}→TagB)
    (k:{s:Site m//q s}→Tree)(UF:I→SU2):Observer:=
  raw out (actualOldRHSOuterRetainedCompletion432 (p:=p)(r:=r)(q:=q) a b k UF)

/-- Exact complete numerical read relation, to be supplied
by the actual selected full physical read source across
global completions and actual whole provenance table. It
must hold for all genuine retained tags/frozen/aux samples,
not just physical output V agreement. -/
variable (hRead:∀out ω ω',ActualOldRHSOuterRetainedAgreement432 (p:=p)(r:=r)(q:=q) ω ω'→
    raw out ω=raw out ω')

theorem actualOldRHSLocalF_lift_eq_completeRaw432(out:Out)(ω:Whole):
    actualOldReverseLocalObserverLift432 Len
      (actualOldRHSLocalFfromCompleteRaw432 rF rC (p:=p)(r:=r)(q:=q) raw out) ω=
        raw out ω:=
  (hRead out ω _ (actualOldRHSOuterCompletionAgreement432 (p:=p)(r:=r)(q:=q) ω)).symm


/-- Scalar local observer Borel on its actual retained frozen
projection follows from the full physical observer's Borel
property at each original fixed tag. Omitted Haar slots are
proof-only constants. -/
variable (hF:∀out ω,AuxIntegrable Len (raw out ω))
variable (hMeasFull:∀out tag,Measurable (fun V:(I⊕J)→SU2=>
  repairAuxRead Len (raw out (tag,V))))

theorem actualOldRHSLocalFfromCompleteRawAuxInt432(out:Out)
    (a:{s:Site m//p s}→TagA)(b:{e:Link m//r e}→TagB)
    (k:{s:Site m//q s}→Tree)(UF:I→SU2):
    AuxIntegrable Len (actualOldRHSLocalFfromCompleteRaw432 rF rC
      (p:=p)(r:=r)(q:=q) raw out a b k UF):=
  hF out _

theorem actualOldRHSLocalFfromCompleteRawMeasurable432(out:Out)
    (a:{s:Site m//p s}→TagA)(b:{e:Link m//r e}→TagB)
    (k:{s:Site m//q s}→Tree):
    Measurable (fun UF:I→SU2=>repairAuxRead Len
      (actualOldRHSLocalFfromCompleteRaw432 rF rC
        (p:=p)(r:=r)(q:=q) raw out a b k UF)):=by
  let tag:OriginalWholeTag944 m TagA TagB (Site m→Tree):=
    (actualOldRHSOuterRetainedCompletion432 (p:=p)(r:=r)(q:=q)
      a b k (fun _=>1)).1
  have hpad:Measurable (fun UF:I→SU2=>(Sum.elim UF (fun _=>1):I⊕J→SU2)):=by
    apply measurable_pi_lambda
    intro i
    cases i with
    | inl i=>exact measurable_pi_apply i
    | inr i=>exact measurable_const
  exact (hMeasFull out tag).comp hpad

end
end Step17Source.Occupied.Marked
