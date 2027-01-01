import Step05ActualNativeA0AdmittedAliasMode432
import ActualOldNativeWaveEndpointCore432
import Step05ActualNativeOriginalEmitterUnified432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeA0CenteredResidueBound432(step:ActualOrdinaryHistoryStep)(r:HistAlias step.L):
    ∀i,|(actualA0CenteredResidueLift432 step r i:ℝ)|≤(step.L:ℝ)/2:=by
  intro i
  have hLo:-(step.L:ℤ)≤2*actualA0CenteredResidueLift432 step r i:=by
    unfold actualA0CenteredResidueLift432
    omega
  have hHi:2*actualA0CenteredResidueLift432 step r i≤(step.L:ℤ):=by
    unfold actualA0CenteredResidueLift432
    have h:=(r i).isLt
    omega
  have h1:-(step.L:ℝ)≤2*(actualA0CenteredResidueLift432 step r i:ℝ):=by exact_mod_cast hLo
  have h2:2*(actualA0CenteredResidueLift432 step r i:ℝ)≤(step.L:ℝ):=by exact_mod_cast hHi
  rw [abs_le]
  constructor <;> linarith

/-- The complex-linear extension of the actual literal native A0 operation,
not a substitute stationary linear solve. -/
def rawTopNativeComplexStationaryA0432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:Link M.val→Fin 3→ℂ)(e:Link N.val)(c:Fin 3):ℂ:=
  ∑'z:LiftVector,∑j:Fin 4,
    (actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
      (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 j z:ℂ)*
    B (actualA0OriginalNativeSiteOfCoord432
      (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+
        (z k:ZMod M.val)),j) c

theorem rawTopNativeComplexA0RealRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:RawTopPhysicalPotential432 M.val)(e:Link N.val)(c:Fin 3):
    (rawTopOriginalNativeStationaryA0432 N M steps step B e c:ℂ)=
      rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step
        (fun e c=>(B e c:ℂ)) e c:=by
  unfold rawTopOriginalNativeStationaryA0432 rawTopNativeComplexStationaryA0432
  rw [Complex.ofReal_tsum]
  simp

theorem rawTopNativeComplexA0AdmittedWaveRead432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd':step.L%2=1)(hL':3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)
    (hNM:N.val=step.L*M.val)(a:HistAlias M.val)(b:Fin 4→Fin 3→ℂ)(e:Link N.val)(c:Fin 3):
    let m:=actualPhysicalCenteredMeshIndex432 M a
    let p:=actualPhysicalMeshMomentum432 M m
    rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step
      (fun ec d=>actualOldNativeDFT432 M a ec.1*b ec.2 d) e c=
      ∑l:HistAlias step.L,
        actualOldNativePeriodicWave432 (actualOldFineAliasIndex432 (M:=M) step.L m l) e.1*
        (∑j:Fin 4,actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step
          (fun k=>(p k:ℂ)) l e.2 j*b j c):=by
  intro m p
  let y:=nativeCenteredParent (m:=M.val) step.L e.1
  let wave:=actualPhysicalCenteredMeshWave432 M m 0 y
  let r:=actualA0OriginalNativeRegisteredResidue432 step e.1
  let coeff:=fun z j=>actualA0LiteralCenteredPhysicalCoeff432
    (actualOrdinaryBareDiagonalHistory432 steps) step r e.2 j z
  let ph:=fun l=>Complex.exp (Complex.I*(∑k,histAliasMomentum step.L
        (fun k=>(p k:ℂ)) l k*(actualA0CenteredResidueLift432 step r k:ℂ)))
  have hr:∀i,|(actualA0CenteredResidueLift432 step r i:ℝ)|≤(step.L:ℝ)/2:=rawTopNativeA0CenteredResidueBound432 step r
  have hs(j:Fin 4):HasSum (fun z:LiftVector=>(coeff z j:ℂ)*
      Complex.exp (Complex.I*(dotLift p z:ℂ)))
    (∑l:HistAlias step.L,ph l*actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step
          (fun k=>(p k:ℂ)) l e.2 j):=
    rawTopNativeA0AdmittedAliasMode432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκ hκ' hL hOdd (actualA0CenteredResidueLift432 step r) hr e.2 j a
  have hw(z:LiftVector):actualOldNativeDFT432 M a (actualA0OriginalNativeSiteOfCoord432
      (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+
        (z k:ZMod M.val)))=wave*Complex.exp (Complex.I*(dotLift p z:ℂ)):=by
    unfold actualOldNativeDFT432 actualOldNativePeriodicWave432
    have hxy:toNativeSite (actualA0OriginalNativeSiteOfCoord432
      (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+
        (z k:ZMod M.val)))=actualOldNativePeriodicLift432 y z:=by
      funext k
      have h:∀u:Site M.val,toNativeSite u k=actualA0OriginalNativeSiteCoord432 u k:=by
        intro u
        unfold toNativeSite
        rw [←actualA0OriginalNativeCoordinateVal432]
        exact ZMod.natCast_zmod_val _
      rw [h,actualA0OriginalNativeCoordSite432]
      rfl
    rw [hxy]
    exact actualPhysicalCenteredMeshWaveShift432 m 0 y z
  have hphase(l:HistAlias step.L):
    actualOldNativePeriodicWave432 (N:=N) (actualOldFineAliasIndex432 (M:=M) step.L m l) e.1=wave*ph l:=
    actualOldFineAliasNativeWave432 step.L step.hL hNM m l e.1
  have htotal:HasSum (fun z:LiftVector=>∑j:Fin 4,(coeff z j:ℂ)*
        ((wave*Complex.exp (Complex.I*(dotLift p z:ℂ)))*b j c))
      (∑j:Fin 4,(wave*b j c)*(∑l:HistAlias step.L,ph l*actualRegularA0Alias
        (actualOrdinaryBareDiagonalHistory432 steps) step (fun k=>(p k:ℂ)) l e.2 j)):=by
    have hi(j:Fin 4):HasSum (fun z:LiftVector=>(coeff z j:ℂ)*
        ((wave*Complex.exp (Complex.I*(dotLift p z:ℂ)))*b j c))
      ((wave*b j c)*(∑l:HistAlias step.L,ph l*actualRegularA0Alias
        (actualOrdinaryBareDiagonalHistory432 steps) step (fun k=>(p k:ℂ)) l e.2 j)):=by
      have hf:(fun z:LiftVector=>(coeff z j:ℂ)*((wave*Complex.exp (Complex.I*(dotLift p z:ℂ)))*b j c))=
        fun z=>(wave*b j c)*((coeff z j:ℂ)*Complex.exp (Complex.I*(dotLift p z:ℂ))) :=by
        funext z
        ring
      rw [hf]
      exact (hs j).mul_left (wave*b j c)
    exact hasSum_sum fun j _=>hi j
  unfold rawTopNativeComplexStationaryA0432
  simp_rw [hw]
  change (∑'z:LiftVector,∑j:Fin 4,(coeff z j:ℂ)*((wave*Complex.exp (Complex.I*(dotLift p z:ℂ)))*b j c))=_
  rw [htotal.tsum_eq]
  simp_rw [hphase,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeComplexA0AdmittedWaveRead432
