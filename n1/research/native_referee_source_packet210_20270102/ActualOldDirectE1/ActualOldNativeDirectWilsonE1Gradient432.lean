import ActualOldNativeDirectStationaryRootedBondGradient432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldNativeDirectWilsonFineGradientZero432(φ:Site n→ℝ)(x:Site n)(i j:Fin 4):
    curl (gradient φ) x i j=0:=by
  unfold curl gradient
  rw [advance_comm x i j]
  ring

/-- Literal native linear noise difference on the reconstructed old
actual ordered rooted predictor. Both polarities vanish identically;
the actual original row sign can be retained at its caller. -/
def actualOldNativeDirectWilsonNoiseLinear432(L J:ℕ)(hL:0<L)(hn:n=L*m)(κ:ℝ)
    (y:Site m)(μ:Fin 4)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (member:(Fin J→Fin 4→Fin L)→I)(A:Cochain n)(B:Cochain m):ℝ:=
  Real.sqrt κ*(B (y,μ)-actualOldNativeDirectStationaryRootedBond432 L J hL hn y μ lift σL σR r0 member A)

theorem actualOldNativeDirectWilsonNoiseGradientZero432(L J:ℕ)(hL:0<L)(hn:n=L*m)(κ:ℝ)
    (y:Site m)(μ:Fin 4)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (member:(Fin J→Fin 4→Fin L)→I)(h0:lift r0=0)(φ:Site m→ℝ):
    actualOldNativeDirectWilsonNoiseLinear432 L J hL hn κ y μ lift σL σR r0 member
      (gradient (fun x=>φ (physicalParent (m:=m) L x))) (gradient φ)=0:=by
  unfold actualOldNativeDirectWilsonNoiseLinear432
  rw [actualOldNativeDirectStationaryRootedBondPhysicalGradient432 L J hL hn y μ lift σL σR r0 member h0 φ,
    sub_self,mul_zero]

theorem actualOldNativeDirectWilsonSumSignedZero432(x:Site n)(p:List Step):
    sumSigned (0:Cochain n) x p=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>cases s <;> simp [sumSigned,stepVal,ih]

theorem actualOldNativeDirectWilsonRootedZero432(L J:ℕ)(hL:0<L)(hn:n=L*m)
    (y:Site m)(μ:Fin 4)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (member:(Fin J→Fin 4→Fin L)→I):
    actualOldNativeDirectStationaryRootedBond432 L J hL hn y μ lift σL σR r0 member 0=0:=by
  simp [actualOldNativeDirectStationaryRootedBond432,rootedBond,frameResponse,actualOldNativeDirectWilsonSumSignedZero432]

theorem actualOldNativeDirectWilsonNoiseColorOff432(L J:ℕ)(hL:0<L)(hn:n=L*m)(κ:ℝ)
    (y:Site m)(μ:Fin 4)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (member:(Fin J→Fin 4→Fin L)→I)
    (A:Link n×Fin 3→ℝ)(B:Link m×Fin 3→ℝ)(c:Fin 3)
    (hA:∀e,A (e,c)=0)(hB:∀e,B (e,c)=0):
    actualOldNativeDirectWilsonNoiseLinear432 L J hL hn κ y μ lift σL σR r0 member
      (fun e=>A (e,c)) (fun e=>B (e,c))=0:=by
  have hA':(fun e=>A (e,c))=(0:Cochain n):=funext hA
  have hB':(fun e=>B (e,c))=(0:Cochain m):=funext hB
  rw [hA',hB']
  simp [actualOldNativeDirectWilsonNoiseLinear432,actualOldNativeDirectWilsonRootedZero432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectWilsonFineGradientZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectWilsonNoiseGradientZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectWilsonNoiseColorOff432
