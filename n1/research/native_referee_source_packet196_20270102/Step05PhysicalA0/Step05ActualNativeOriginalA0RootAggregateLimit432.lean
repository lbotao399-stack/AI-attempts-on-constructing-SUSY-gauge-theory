import Step05ActualNativeOriginalA0TensorSubstitutionLimit432
import Step05ActualNativeRootPinSubstitution432
import Step05ActualNativePhysicalCubicForceExchangeLimit432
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
local instance a0AggN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance a0AggM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance a0AggMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local instance a0AggNatM(n:ℕ):NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
local instance a0AggNatMetric(n:ℕ):PseudoMetricSpace (NativeSite (n+1)):=nativeCoarseMetric (n+1)
local notation "S" n=>RawTopNativeJointAllSlot432 (NF n) (MC n)
local notation "E" n=>rawTopNativeDirectStoredAllCell432 step n
local notation "D" n=>rawTopNativeDirectStoredStrikeCell432 n
local instance a0AggDec (n:ℕ):DecidableEq (S n):=Classical.decEq _
set_option maxHeartbeats 3000000


/-- Original A0-substituted rooted coefficient: all roots are summed
    with a true single external numbered pin. No period root count. -/
theorem rawTopNativeActualA0RootAggregateLimit432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (k:ℕ){R:ℕ→Type}[∀n,Fintype (R n)][∀n,DecidableEq (R n)]
    {C:Type}[Fintype C](ER:∀n:ℕ,R n≃NativeSite (MC n).val×C)
    (T:∀n:ℕ,R n→(Fin k→S n)→ℝ)
    (y:Fin k→LiftVector)(q:Fin k→Fin 4×Fin 3)(s:Fin k)
    (ρ H:ℝ)(hρ:0<ρ)(hH:0≤H)
    (hRoot:∀ᶠ n:ℕ in atTop,rawTopNativeRootPinBound432 (fun r=>(ER n r).1)
        (rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L) ρ (T n) H)
    (hT:∀x:LiftVector,∀c:C,∀z:Fin k→LiftVector,∀a:Fin k→RawTopNativeDirectA0CellLabel432 step.L,
      CauchySeq (fun n:ℕ=>T n ((ER n).symm (fun j=>(x j:ZMod (MC n).val),c))
        (fun t=>(E n).symm (fun j=>(z t j:ZMod (MC n).val),a t)))):
    CauchySeq (fun n:ℕ=>∑r:R n,rawTopNativeTensorSubst432 (T n)
      (rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step) r
      (fun t=>(D n).symm (fun j=>(y t j:ZMod (MC n).val),q t))) :=by
  classical
  obtain ⟨η,B,hη,hB,hCap⟩:=rawTopNativeActualA0OriginalAdmittedAllCellWeighted432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  let σ:=min ρ η
  have hσ:0<σ:=lt_min hρ hη
  let A:=fun n:ℕ=>rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step
  let i0:=fun n:ℕ=>rawTopNativeCoarseSourceAnchor432 (M:=MC n)
  let j0:=fun n:ℕ=>rawTopNativeJointAllAnchor432 (N:=NF n) (M:=MC n) step.L
  let Q:=fun n:ℕ=>fun t:Fin k=>(D n).symm (fun j=>(y t j:ZMod (MC n).val),q t)
  let V:=fun n:ℕ=>rawTopNativeTensorSubst432 (T n) (A n)
  have hDist(n:ℕ)(x:LiftVector)(c:Fin 4×Fin 3):
      dist (0:NativeSite (MC n).val) (i0 n ((D n).symm (fun j=>(x j:ZMod (MC n).val),c)))≤
        (rawTopNativeDirectCoverLength432 x:ℝ):=by
    have he:i0 n ((D n).symm (fun j=>(x j:ZMod (MC n).val),c))=(fun j=>(x j:ZMod (MC n).val)):=by
      change ((D n) ((D n).symm (fun j=>(x j:ZMod (MC n).val),c))).1=_
      rw [Equiv.apply_symm_apply]
    rw [he]
    change @dist (NativeSite (n+1)) (nativeCoarseMetric (n+1)).toDist 0 (fun j=>(x j:ZMod (n+1)))≤_
    simpa only [zero_add] using rawTopNativeDirectCoverDist432 n 0 x
  apply rawTopNativePhysicalFixedNumberedRootSumCauchy432 ER i0 V Q s σ (H*B^k)
    hσ (mul_nonneg hH (pow_nonneg hB _)) (rawTopNativeDirectCoverLength432 (y s))
  · filter_upwards [hRoot] with n hn
    refine ⟨hDist n (y s) (q s),?_⟩
    have h1:=rawTopNativeRootPinWeak432 (fun r=>(ER n r).1) (j0 n) σ ρ (min_le_left _ _) (T n) H hn
    have h2:=rawTopNativeRectCapDowngrade432 (j0 n) (i0 n) η σ (min_le_right _ _) (A n) B (hCap n)
    exact (rawTopNativeRootPinSubstitution432 (fun r=>(ER n r).1) (j0 n) (i0 n) σ hσ.le (T n) (A n) H B h1 h2).2.2 s _
  · intro x c
    apply rawTopNativeActualA0RootedSubstitutionLimit432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs k
      (fun n r=>(ER n r).1) T (fun n=>(ER n).symm (fun j=>(x j:ZMod (MC n).val),c))
      y q ρ H hρ hH (rawTopNativeDirectCoverLength432 x)
    · filter_upwards [hRoot] with n hn
      refine ⟨?_,hn.2.1 _⟩
      rw [Equiv.apply_symm_apply]
      change @dist (NativeSite (n+1)) (nativeCoarseMetric (n+1)).toDist 0 (fun j=>(x j:ZMod (n+1)))≤_
      simpa only [zero_add] using rawTopNativeDirectCoverDist432 n 0 x
    · exact hT x c
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualA0RootAggregateLimit432
