import Step05ActualNativeOriginalA0StoredMatrixCore432
import Step05ActualNativeDirectActualA0CellWeighted432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Topology
open Filter
variable {N M:ℕ+}
local instance originalWeightN:NeZero N.val:=⟨N.ne_zero⟩
local instance originalWeightM:NeZero M.val:=⟨M.ne_zero⟩
/-- Exact original physical anchors for the same original A0 full joint
and external-strike slot. -/
def rawTopNativeJointAllAnchor432(L:ℕ):RawTopNativeJointAllSlot432 N M→NativeSite M.val
  | .inl u=>nativeCenteredParent (m:=M.val) L u.1.1
  | .inr (.inl u)=>toNativeSite u.1
  | .inr (.inr u)=>toNativeSite u.1.1
def rawTopNativeCoarseSourceAnchor432(q:Link M.val×Fin 3):NativeSite M.val:=toNativeSite q.1.1

variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeDirectA0N432 step n
local notation "MC" n=>rawTopNativeDirectA0M432 n
local instance originalWeightExpN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance originalWeightExpM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance originalWeightExpMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local instance originalWeightNatM(n:ℕ):NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
local instance originalWeightNatMetric(n:ℕ):PseudoMetricSpace (NativeSite (n+1)):=nativeCoarseMetric (n+1)
local notation "S" n=>RawTopNativeJointAllSlot432 (NF n) (MC n)
local notation "E" n=>rawTopNativeDirectStoredAllCell432 step n
local notation "D" n=>rawTopNativeDirectStoredStrikeCell432 n

theorem rawTopNativeActualA0OriginalJointAnchorRead432(n:ℕ)(p:S n):
    rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L p=((E n) p).1:=by
  rcases p with ⟨⟨x,i⟩,c⟩|⟨x,c⟩|⟨⟨x,i⟩,c⟩
  · change nativeCenteredParent (m:=(MC n).val) step.L x=(rawTopNativeDirectStoredFineCell432 step n x).1
    rw [rawTopNativeDirectStoredFineCellRead432]
  · rfl
  · rfl

theorem rawTopNativeActualA0OriginalAllCellLimit432(steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (x y:LiftVector)(p:RawTopNativeDirectA0CellLabel432 step.L)(q:Fin 4×Fin 3):
    Tendsto (fun n:ℕ=>rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step
      ((E n).symm (fun j=>(x j:ZMod (MC n).val),p)) ((D n).symm (fun j=>(y j:ZMod (MC n).val),q))) atTop
      (𝓝 (rawTopNativeDirectA0CoverCoefficient432 steps step p q (y-x))):=by
  have he:(fun n:ℕ=>rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step
      ((E n).symm (fun j=>(x j:ZMod (MC n).val),p)) ((D n).symm (fun j=>(y j:ZMod (MC n).val),q)))=
    (fun n:ℕ=>rawTopNativeDirectA0AllCellMatrix432 steps step n
      (fun j=>(x j:ZMod (MC n).val),p) (fun j=>(y j:ZMod (MC n).val),q)):=by
    funext n
    rw [rawTopNativeActualA0StoredMatrixDirect432]
    unfold rawTopNativeDirectStoredA0Matrix432
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] <;> rfl
  rw [he]
  exact rawTopNativeDirectA0LiteralAllCellLimit432 steps step hL hOdd hκ hL' hOdd' hJ hκ' x y p q

theorem rawTopNativeActualA0OriginalAdmittedAllCellWeighted432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ):
    ∃ρ B:ℝ,0<ρ∧0≤B∧∀n:ℕ,
    rawTopNativeRectCap432 (rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L)
      (rawTopNativeCoarseSourceAnchor432 (M:=MC n)) ρ
      (rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step) B:=by
  obtain ⟨ρ,B,hρ,hB,hCap⟩:=rawTopNativeDirectA0AdmittedAllCellWeighted432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  refine ⟨ρ,B,hρ,hB,?_⟩
  intro n
  let A:=rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step
  let C:Matrix (NativeSite (MC n).val×RawTopNativeDirectA0CellLabel432 step.L) (NativeSite (MC n).val×(Fin 4×Fin 3)) ℝ:=rawTopNativeDirectA0AllCellMatrix432 steps step n
  let a:=rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L
  let b:=rawTopNativeCoarseSourceAnchor432 (M:=MC n)
  have hRead(p:S n)(q:Link (MC n).val×Fin 3):rawTopNativeRectWeight432 a b ρ A p q=
    rawTopNativeRectWeight432 Prod.fst Prod.fst ρ C ((E n) p) ((D n) q):=by
    unfold rawTopNativeRectWeight432
    change Real.exp (ρ*dist (rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L p) (toNativeSite q.1.1))*|A p q|=_
    rw [rawTopNativeActualA0OriginalJointAnchorRead432 step n]
    unfold A
    rw [rawTopNativeActualA0StoredMatrixDirect432]
    rfl
  refine ⟨hB,?_,?_⟩
  · intro p
    calc
      _=∑q:Link (MC n).val×Fin 3,rawTopNativeRectWeight432 Prod.fst Prod.fst ρ C ((E n) p) ((D n) q):=
        Finset.sum_congr rfl (fun q _=>hRead p q)
      _=∑q:NativeSite (MC n).val×(Fin 4×Fin 3),rawTopNativeRectWeight432 Prod.fst Prod.fst ρ C ((E n) p) q:=
        (D n).sum_comp _
      _≤B:=(hCap n).2.1 _
  · intro q
    calc
      _=∑p:S n,rawTopNativeRectWeight432 Prod.fst Prod.fst ρ C ((E n) p) ((D n) q):=
        Finset.sum_congr rfl (fun p _=>hRead p q)
      _=∑p:NativeSite (MC n).val×RawTopNativeDirectA0CellLabel432 step.L,rawTopNativeRectWeight432 Prod.fst Prod.fst ρ C p ((D n) q):=
        (E n).sum_comp (fun p:NativeSite (MC n).val×RawTopNativeDirectA0CellLabel432 step.L=>rawTopNativeRectWeight432 Prod.fst Prod.fst ρ C p ((D n) q))
      _≤B:=(hCap n).2.2 _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualA0OriginalAllCellLimit432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualA0OriginalAdmittedAllCellWeighted432
