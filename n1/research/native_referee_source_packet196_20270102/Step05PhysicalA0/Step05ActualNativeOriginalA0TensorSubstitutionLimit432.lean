import Step05ActualNativeOriginalA0AllCellWeightedLimit432
import Step05ActualNativePhysicalTensorSubstitutionCauchy432
import ActualHistoryUniformAdmissionRoster432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Topology
open Filter
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeDirectA0N432 step n
local notation "MC" n=>rawTopNativeDirectA0M432 n
local instance a0SubN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance a0SubM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance a0SubMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local instance a0SubNatM(n:ℕ):NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
local instance a0SubNatMetric(n:ℕ):PseudoMetricSpace (NativeSite (n+1)):=nativeCoarseMetric (n+1)
local notation "S" n=>RawTopNativeJointAllSlot432 (NF n) (MC n)
local notation "E" n=>rawTopNativeDirectStoredAllCell432 step n
local notation "D" n=>rawTopNativeDirectStoredStrikeCell432 n
set_option maxHeartbeats 3000000

/-- The actual original A0 full stored matrix, not an independent matrix family,
    supplies the physical numbered substitution in each expanding cell. -/
theorem rawTopNativeActualA0RootedSubstitutionLimit432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (k:ℕ){R:ℕ→Type}(r0:∀n:ℕ,R n→NativeSite (MC n).val)
    (T:∀n:ℕ,R n→(Fin k→S n)→ℝ)(r:∀n:ℕ,R n)
    (y:Fin k→LiftVector)(q:Fin k→Fin 4×Fin 3)
    (ρ H:ℝ)(hρ:0<ρ)(hH:0≤H)(R0:ℕ)
    (hRoot:∀ᶠ n:ℕ in atTop,dist (0:NativeSite (MC n).val) (r0 n (r n))≤R0 ∧
      (∑v:Fin k→S n,rawTopNativeTensorRootWeight432 (r0 n)
        (rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L) ρ (T n) (r n) v)≤H)
    (hT:∀x:Fin k→LiftVector,∀c:Fin k→RawTopNativeDirectA0CellLabel432 step.L,
      CauchySeq (fun n:ℕ=>T n (r n) (fun t=>(E n).symm (fun j=>(x t j:ZMod (MC n).val),c t)))):
    CauchySeq (fun n:ℕ=>rawTopNativeTensorSubst432 (T n)
      (rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step) (r n)
      (fun t=>(D n).symm (fun j=>(y t j:ZMod (MC n).val),q t))) :=by
  classical
  obtain ⟨η,B,hη,hB,hCap⟩:=rawTopNativeActualA0OriginalAdmittedAllCellWeighted432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  have hWidth:=actualHistAdmissionWidths432 J steps hA
  have hOldL:∀s∈steps,1<s.L:=fun s hs=>by have :=(hWidth s hs).2.1; omega
  have hOldOdd:∀s∈steps,s.L%2=1:=fun s hs=>(hWidth s hs).1
  have hOldκ:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hMatrix:∀ᶠ n:ℕ in atTop,∀i:S n,∀j:Link (MC n).val×Fin 3,
      |rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step i j|≤B:=by
    filter_upwards [] with n i j
    let A:=rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step
    let a:=rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L
    let b:=rawTopNativeCoarseSourceAnchor432 (M:=MC n)
    have hExp:1≤Real.exp (η*dist (a i) (b j)):=Real.one_le_exp_iff.mpr (mul_nonneg hη.le dist_nonneg)
    calc
      |A i j|≤rawTopNativeRectWeight432 a b η A i j:=by
        unfold rawTopNativeRectWeight432
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (abs_nonneg (A i j))
      _≤∑j':Link (MC n).val×Fin 3,rawTopNativeRectWeight432 a b η A i j':=
        by
          unfold rawTopNativeRectWeight432
          exact Finset.single_le_sum (f:=fun j'=>Real.exp (η*dist (a i) (b j'))*|A i j'|)
            (fun j' _=>mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
      _≤B:=(hCap n).2.1 i
  have hRoots:∀ᶠ n:ℕ in atTop,dist (0:NativeSite (MC n).val) (r0 n (r n))≤R0∧
      (∑v:Fin k→S n,rawTopNativeTensorRootWeight432 (r0 n) (fun i=>((E n) i).1) ρ (T n) (r n) v)≤H:=by
    filter_upwards [hRoot] with n hn
    have he:rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L=(fun i:S n=>((E n) i).1):=
      funext (rawTopNativeActualA0OriginalJointAnchorRead432 step n)
    rw [he] at hn
    exact hn
  apply rawTopNativePhysicalTensorSubstitutionCauchy432 k (fun n=>E n) r0 T
    (fun n=>rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step) r
    (fun n t=>(D n).symm (fun j=>(y t j:ZMod (MC n).val),q t)) ρ H B hρ hH hB R0 hRoots hMatrix
  · exact hT
  · intro x c t
    exact (rawTopNativeActualA0OriginalAllCellLimit432 step steps hOldL hOldOdd hOldκ
      (by omega) hOdd (by omega) (hmin.trans_le hκs) x (y t) c (q t)).cauchySeq
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualA0RootedSubstitutionLimit432
