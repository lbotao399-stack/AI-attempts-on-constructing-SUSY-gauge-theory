import Step05ActualNativeSignedRootCellLiftCore432
import Step05ActualNativeSignedAverageFromFineRootPin432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology Matrix
open Filter
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeDirectA0N432 step n
local notation "MC" n=>rawTopNativeDirectA0M432 n
local instance actualSA0N(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance actualSA0M(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance actualSA0Metric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local instance actualSA0FineMetric(n:ℕ):PseudoMetricSpace (NativeSite (NF n).val):=nativeCoarseMetric (NF n).val
local instance actualSA0Dec(n:ℕ):DecidableEq (RawTopNativeJointAllSlot432 (NF n) (MC n)):=Classical.decEq _
local notation "S" n=>RawTopNativeJointAllSlot432 (NF n) (MC n)
local notation "E" n=>rawTopNativeDirectStoredAllCell432 step n
local notation "D" n=>rawTopNativeDirectStoredStrikeCell432 n

def rawTopNativeJointAllCellLiftLabel432(x:LiftVector)(p:RawTopNativeDirectA0CellLabel432 step.L):RawTopNativeLiftedAllSlot432:=
  match p with
  | .inl (.inl (r,i),c)=>.inl ((rawTopNativeGaugeLiftedCellCoord432 step.L x r,i),c)
  | .inl (.inr (),c)=>.inr (.inl (x,c))
  | .inr (i,c)=>.inr (.inr ((x,i),c))

theorem rawTopNativeJointAllCellLiftRead432(n:ℕ)(x:LiftVector)(p:RawTopNativeDirectA0CellLabel432 step.L):
    (E n).symm (fun j=>(x j:ZMod (MC n).val),p)=
      rawTopNativeJointAllPeriodize432 (NF n) (MC n) (rawTopNativeJointAllCellLiftLabel432 step x p):=by
  have hy:(actualOldNativeSiteEquiv432 (MC n)).symm (fun j=>(x j:ZMod (MC n).val))=
    rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x:=by
    apply (actualOldNativeSiteEquiv432 (MC n)).injective
    rw [Equiv.apply_symm_apply]
    exact (rawTopNativeLiftedNativeCoord432 x).symm
  rcases p with ⟨⟨r,i⟩|u,c⟩|⟨i,c⟩
  · change (.inl (((rawTopNativeDirectStoredFineCell432 step n).symm (fun j=>(x j:ZMod (MC n).val),r),i),c):S n)=_
    have he:(rawTopNativeDirectStoredFineCell432 step n).symm (fun j=>(x j:ZMod (MC n).val),r)=
      rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) (rawTopNativeGaugeLiftedCellCoord432 step.L x r):=by
      change (actualOldUncutPhysicalCellEquiv432 step.L step.hL (show (NF n).val=step.L*(MC n).val from rfl)).symm
        ((actualOldNativeSiteEquiv432 (MC n)).symm (fun j=>(x j:ZMod (MC n).val)),r)=_
      rw [hy,rawTopNativeOriginalFineCellLiftRead432]
    rw [he]
    rfl
  · cases u
    change (.inr (.inl ((actualOldNativeSiteEquiv432 (MC n)).symm (fun j=>(x j:ZMod (MC n).val)),c)):S n)=_
    rw [hy];rfl
  · change (.inr (.inr (((actualOldNativeSiteEquiv432 (MC n)).symm (fun j=>(x j:ZMod (MC n).val)),i),c)):S n)=_
    rw [hy];rfl

set_option maxHeartbeats 3000000
/-- True signed original physical fine/prior root and all-strike input,
    before-period A0 weighted original matrix. No independent signed
    root convergence or root-cell incidence is supplied. -/
theorem rawTopNativeOriginalSignedA0RootAggregate432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (k:ℕ)(pin:Fin k)(cut center:LiftVector)
    (T:∀N:ℕ+,Site N.val→(Fin k→RawTopNativePhysicalJetSlot432 N.val)→ℝ)
    (σ B:ℝ)(hσ:0<σ)(hB:0≤B)
    (hRoot:∀N:ℕ+,letI:NeZero N.val:=⟨N.ne_zero⟩;letI:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
      rawTopNativeRootPinBound432 (nativeCenteredParent (m:=N.val) 1)
        (fun q:RawTopNativePhysicalJetSlot432 N.val=>nativeCenteredParent (m:=N.val) 1 q.1.1) σ (T N) B)
    (hT:∀x:LiftVector,∀q:Fin k→RawTopNativeLiftedJetSlot432,
      CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
        T N (rawTopNativePeriodizeLiftSite432 x) (fun t=>rawTopNativePeriodizeLiftJet432 (q t))))
    (y:Fin k→LiftVector)(q:Fin k→Fin 4×Fin 3):
    CauchySeq (fun n:ℕ=>∑r:RawTopOrdinarySignedChannel432×Site (NF n).val,
      rawTopNativeTensorSubst432
        (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
          (rawTopNativeSignedAverageRootTensor432 (NF n) (T (NF n)) (fun j=>(cut j:ZMod (NF n).val))
            (fun j=>(center j:ZMod (NF n).val))))
        (rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step) r
        (fun t=>(D n).symm (fun j=>(y t j:ZMod (MC n).val),q t))) :=by
  classical
  let ρ:=σ/4
  have hρ:0<ρ:=div_pos hσ (by norm_num)
  let R:=fun n:ℕ=>RawTopOrdinarySignedChannel432×Site (NF n).val
  let c0:=fun n:ℕ=>fun j:Fin 4=>(cut j:ZMod (NF n).val)
  let c1:=fun n:ℕ=>fun j:Fin 4=>(center j:ZMod (NF n).val)
  let ER:=fun n:ℕ=>rawTopNativeSignedRootCellEquiv432 (N:=NF n) (M:=MC n) (step:=step) (hNM:=rfl) (c0 n) (c1 n)
  let U:=fun n:ℕ=>rawTopNativeSignedAverageRootTensor432 (NF n) (T (NF n)) (c0 n) (c1 n)
  let V:=fun n:ℕ=>rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n)) (U n)
  let H:=((Real.exp ρ)^k*B)
  apply rawTopNativeActualA0RootAggregateLimit432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs k ER V y q pin ρ H hρ (mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) hB)
  · apply Eventually.of_forall
    intro n
    have h1:=rawTopNativeSignedAverageFromFineRootPin432 (NF n) (MC n) step.L (by rfl) ρ σ hρ.le (by dsimp [ρ];linarith)
      (c0 n) (c1 n) (T (NF n)) B (hRoot (NF n))
    have h2:=rawTopNativeFineJointTensorRootPin432 (NF n) (MC n) step.L _ ρ (U n) H h1
    have he:rawTopNativeSignedAverageAnchor432 (NF n) (MC n) step.L (c0 n) (c1 n)=(fun r:R n=>(ER n r).1):=
      funext (rawTopNativeSignedRootCellAnchor432 (hNM:=rfl) (c0 n) (c1 n))
    rw [he] at h2
    exact h2
  · intro x c z a
    let l:=rawTopNativeSignedLiftInverseSite432 cut center c.1 (rawTopNativeGaugeLiftedCellCoord432 step.L x c.2)
    have he(n:ℕ):(ER n).symm (fun j=>(x j:ZMod (MC n).val),c)=
      (c.1,rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) l):=
      rawTopNativeSignedRootCellLiftRead432 (hNM:=rfl) cut center x c.1 c.2
    simp_rw [he,rawTopNativeJointAllCellLiftRead432 step]
    apply rawTopNativeFineZeroExtendCauchy432 step R U
      (fun n=>(c.1,rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) l))
      (fun t=>rawTopNativeJointAllCellLiftLabel432 step (z t) (a t))
    intro v
    let F:=fun N:ℕ+=>letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeSignedAverageRootTensor432 N (T N) (fun j=>(cut j:ZMod N.val))
        (fun j=>(center j:ZMod N.val)) (c.1,rawTopNativePeriodizeLiftSite432 l)
        (fun t=>rawTopNativePeriodizeLiftJet432 (v t))
    exact rawTopNativeFinePhysicalPeriodReindex432 step F
      (rawTopNativeSignedAverageFixedRootLimit432 (fun n=>T ⟨n+1,Nat.succ_pos n⟩) cut center c.1 l v (hT l))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllCellLiftRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalSignedA0RootAggregate432
