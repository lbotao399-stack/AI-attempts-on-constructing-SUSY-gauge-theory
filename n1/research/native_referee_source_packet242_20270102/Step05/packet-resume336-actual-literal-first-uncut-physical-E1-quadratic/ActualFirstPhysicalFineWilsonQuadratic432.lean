import ActualFirstPhysicalChordRadialQuadratic432
import ActualFirstCompactSignedInput432
import OriginalActualRepairPathCompatibility851

/-! The original physical fine positive plaquette Wilson cost at
flat insertion, through degree2, is exactly the square of the
actual four stored-link curl, with true predecessor for reverse
steps. No shortcut path, no independently fitted F1. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix Topology
open Filter
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstPhysicalInsertedPathGroup432(U:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step):
    actualFramePathGroup432 U a x p=signedTransport (actualOldPhysicalInsertedField432 U a) x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [actualFramePathGroup432,signedTransport,ih]
    cases s with
    | inl j=>rfl
    | inr j=>
      simp only [actualFrameStepGroup432,stepUnit,actualOldPhysicalInsertedField432]
      rw [mul_inv_rev,actualOldFrameExpGroupNegInv432]

theorem actualFirstPhysicalFineWilsonEntryTangent432(A:ActualFrameInput n)(x:Site n)(i j:Fin 4)
    (a' b':Fin 2):
    HasDerivAt (fun t:ℝ=>fundamental (plaquetteGroup (actualOldPhysicalInsertedField432 (fun _=>1) (t • A)) x i j) a' b')
      (actualFrameLie (fun c=>curl (fun e=>A (e,c)) x i j) a' b') 0:=by
  let p:=physicalPlaquetteRoute i j
  have h:=actualFrameFlatPathTangent432 A x p a' b'
  have hsum:(fun c=>sumSigned (fun e=>A (e,c)) x p)=(fun c=>curl (fun e=>A (e,c)) x i j):=by
    funext c
    have h1:retreat (advance (advance x i) j) i=advance x j:=by rw [advance_comm,retreat_advance]
    have h2:retreat (advance x j) j=x:=retreat_advance _ _
    simp [p,physicalPlaquetteRoute,sumSigned,stepVal,stepEnd,h1,h2,curl]
    <;> ring
  rw [hsum] at h
  simp_rw [←actualPlaquetteTransport,←actualFirstPhysicalInsertedPathGroup432,actualFramePathGroupRead432]
  exact h

theorem actualFirstPhysicalFineWilsonQuadratic432(A:ActualFrameInput n)(x:Site n)(i j:Fin 4):
    Tendsto (fun t:ℝ=>(1-(1/2:ℝ)*traceReal (plaquette (actualOldPhysicalInsertedField432 (fun _=>1) (t • A)) x i j))/t^2)
      (𝓝[≠] 0) (𝓝 ((1/2:ℝ)*∑c:Fin 3,(curl (fun e=>A (e,c)) x i j)^2)):=by
  let u:=fun t:ℝ=>plaquetteGroup (actualOldPhysicalInsertedField432 (fun _=>1) (t • A)) x i j
  have h0:u 0=1:=by simp [u,actualOldPhysicalInsertedFieldZero432,zero_smul,plaquetteGroup]
  have hD:∀a b,HasDerivAt (fun t:ℝ=>fundamental (u t) a b)
      (actualFrameLie (fun c=>curl (fun e=>A (e,c)) x i j) a b) 0:=
    fun a b=>actualFirstPhysicalFineWilsonEntryTangent432 A x i j a b
  have h:=actualFirstPhysicalChordRadialQuadratic432 u _ h0 hD
  simpa only [u,plaquetteGroup,plaquette,fund_mul,fund_inv] using h
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPhysicalInsertedPathGroup432
#print axioms Step17Source.Occupied.HardTwo.actualFirstPhysicalFineWilsonEntryTangent432
#print axioms Step17Source.Occupied.HardTwo.actualFirstPhysicalFineWilsonQuadratic432
