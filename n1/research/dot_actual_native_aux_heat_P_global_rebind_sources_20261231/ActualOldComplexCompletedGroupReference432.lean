import ActualOldCompletedGroupReferenceRead432
import ActualOldEffectiveComplexBondRoster432

/-! Actual complex normalized raw-bond extension of the complete
old group reference read. Native D carries the effective real
coefficient z.re. The signed observer includes exactly the
retained physical complex density ratio. No independent
interacting measure or repeated per-path normalizer. -/
namespace Step17Source.Occupied.Marked
open XuGap
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualStationaryCompleteRawRead944
  XuGap.ActualStationaryCompleteRepairRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {C Aux G X : Type*} [Fintype C] [DecidableEq C]
  [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]

/-- Scalar depending on the held raw field and true tag is
constant in the subsequent actual repair observation. -/
theorem actualOldRepairAuxRead_mul_const432 (len:C→ℕ)
    (F:AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)(r:ℂ):
    repairAuxRead len (fun q m g t=>F q m g t*r)=
      repairAuxRead len F*r:=by
  unfold repairAuxRead
  simp_rw [integral_mul_const,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro m _
  ring

variable {n m : ℕ} {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
variable {I J : Type*} [Fintype I] [Fintype J] {S O : Type*}
variable {p : Site m→Prop} {r : Link m→Prop} {q : Site m→Prop}
variable [DecidablePred p] [DecidablePred r] [DecidablePred q]
variable (z:ℂ)
variable (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
      (K:=I⊕J) S O z.re) (x:S) (len:C→ℕ)
variable (R : RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len)

/-- The actual COMPLETE local group observer without its
normalized raw-bond reference factor. All its physical
seed/ratio/score/one-used-Gaussian payload remains intact. -/
variable (F:({u:Site m//p u}→A)→({e:Link m//r e}→B)→
      ({u:Site m//q u}→T)→(I→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)

def actualOldComplexCompletedReferenceLocal432:ℂ:=
  ∑ i:({u:Site m//p u}→A),∑ j:({e:Link m//r e}→B),
  ∑ k:({u:Site m//q u}→T),
  (∫ V:I→SU2,repairAuxRead len (F i j k V)*
      actualOldComplexRawRoster432 z (R.qLocal i j k) V
      ∂(Measure.pi fun _ :I=>gaugeHaar))*
    (∏ u:{u:Site m//p u},(D.s x (D.U x) u (i u):ℂ))*
    (∏ e:{e:Link m//r e},(R.bLocal i e (j e):ℂ))*
    (∏ u:{u:Site m//q u},(R.treeW u (k u):ℂ))

/-- Actual real-reference record has the exact one complex
retained raw density ratio in its observer. The complete
physical local query/repair equality is still a real source
receipt; this does not manufacture a new record. -/
theorem actualOldComplexCompletedReferenceLocal_eq432
    (hz:0≤z.re)
    (hRead:∀i j k V c a g t,R.localF i j k V c a g t=
      F i j k V c a g t*actualOldComplexRawRatio432 z (R.qLocal i j k) V):
    R.read=actualOldComplexCompletedReferenceLocal432 z D x len R F:=by
  rw [R.read_eq_local hz]
  unfold actualOldComplexCompletedReferenceLocal432
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  congr 1
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun V=>by
    have hF:R.localF i j k V=(fun c a g t=>F i j k V c a g t*
        actualOldComplexRawRatio432 z (R.qLocal i j k) V):=by
      funext c a g t
      exact hRead i j k V c a g t
    rw [hF,actualOldRepairAuxRead_mul_const432,mul_assoc,
      ←actualOldComplexRawRoster_reweight432 z hz])

end
end Step17Source.Occupied.Marked
