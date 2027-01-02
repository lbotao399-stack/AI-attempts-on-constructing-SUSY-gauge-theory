import ActualOldNativeInvariantColorLinearZero432
import ActualOldNativeDirectStationaryCoarseLogGauge432
import ActualOldFrameExpGroupCore432
import Mathlib.Analysis.Calculus.FDeriv.Linear
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairedGaugeFrame851
open scoped Topology BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {J:Type}[Fintype J]
def actualOldNativePiColorRotateLinear432(c:Fin 3): (J×Fin 3→ℝ)→ₗ[ℝ](J×Fin 3→ℝ) where
  toFun:=actualOldNativePiColorRotateInput432 c
  map_add' u v:=by
    funext i
    simp [actualOldNativePiColorRotateInputRead432,Pi.add_apply]
    split <;> ring
  map_smul' t u:=by
    funext i
    simp [actualOldNativePiColorRotateInputRead432,Pi.smul_apply,smul_eq_mul]
def actualOldNativePiColorRotateCLM432(c:Fin 3):(J×Fin 3→ℝ)→L[ℝ](J×Fin 3→ℝ):=
  (actualOldNativePiColorRotateLinear432 c).toContinuousLinearMap
theorem actualOldNativeInvariantColorFDerivZero432
    (F:(J×Fin 3→ℝ)→ℝ)(D:(J×Fin 3→ℝ)→L[ℝ]ℝ)
    (hF:HasFDerivAt F D 0)(hInv:∀c v,F (actualOldNativePiColorRotateInput432 c v)=F v):
    D=0:=by
  have hLin:∀c v,D (actualOldNativePiColorRotateInput432 c v)=D v:=by
    intro c v
    let P:=(actualOldNativePiColorRotateCLM432 (J:=J) c)
    have hF':HasFDerivAt F D (P 0):=by simpa using hF
    have hComp:HasFDerivAt (fun v=>F (P v)) (D.comp P) 0:=hF'.comp 0 P.hasFDerivAt
    have he:(fun v=>F (P v))=F:=funext (hInv c)
    rw [he] at hComp
    exact DFunLike.congr_fun (hComp.unique hF) v
  have h:=actualOldNativeInvariantColorLinearZero432 D.toLinearMap hLin
  ext v
  exact DFunLike.congr_fun h v

theorem actualOldNativeFrameExpGroupConjugate432(u:SU2)(v:Fin 3→ℝ):
    actualFrameExpGroup (actualOldRootColorRotate432 u v)=u*actualFrameExpGroup v*u⁻¹:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup (actualOldRootColorRotate432 u v))=
    fundamental (u*actualFrameExpGroup v*u⁻¹)
  rw [actualFrameExpGroupMatrix,fund_mul,fund_mul,actualFrameExpGroupMatrix,actualOldFrameExpGauge432]

variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
def actualOldNativeDirectDualPhysicalScalar432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readF readX:Link n→List Read)(readC:Link m→List Read)(lo hi:ℝ)(y:NativeSite m)
    (v:((Link n⊕Link m)×Fin 3)→ℝ):ℝ:=
  (actualOldNativeDirectStationaryCoarseLogSum432 L hL hn
    (fun e=>actualFrameExpGroup (fun c=>v (.inl e,c)))
    (fun e=>actualFrameExpGroup (fun c=>v (.inr e,c)))
    cutF cutC η K a readF readX readC lo hi y).re

theorem actualOldNativeDirectDualPhysicalScalarPiGauge432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readF readX:Link n→List Read)(readC:Link m→List Read)(lo hi:ℝ)(y:NativeSite m)
    (c:Fin 3)(v:((Link n⊕Link m)×Fin 3)→ℝ):
    actualOldNativeDirectDualPhysicalScalar432 L hL hn cutF cutC η K a readF readX readC lo hi y
      (actualOldNativePiColorRotateInput432 c v)=
    actualOldNativeDirectDualPhysicalScalar432 L hL hn cutF cutC η K a readF readX readC lo hi y v:=by
  let g:=actualOldNativePiColorRotation432 c
  have hF:(fun e:Link n=>actualFrameExpGroup (fun d=>actualOldNativePiColorRotateInput432 c v (.inl e,d)))=
      gaugeFrame (fun _=>g) (fun e:Link n=>actualFrameExpGroup (fun d=>v (.inl e,d))):=by
    funext e
    exact actualOldNativeFrameExpGroupConjugate432 g (fun d=>v (.inl e,d))
  have hC:(fun e:Link m=>actualFrameExpGroup (fun d=>actualOldNativePiColorRotateInput432 c v (.inr e,d)))=
      gaugeFrame (fun _=>g) (fun e:Link m=>actualFrameExpGroup (fun d=>v (.inr e,d))):=by
    funext e
    exact actualOldNativeFrameExpGroupConjugate432 g (fun d=>v (.inr e,d))
  unfold actualOldNativeDirectDualPhysicalScalar432
  rw [hF,hC,actualOldNativeDirectStationaryCoarseLogGauge432 L hL hn _ _ (fun _=>g) (fun _=>g) (fun _=>rfl)]

/-- Actual direct first stationary contour has no linear color source,
so its true old A2 correction does not enter the quadratic once the
original scalar first differentiability is proved. -/
theorem actualOldNativeDirectDualPhysicalScalarFirstZero432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readF readX:Link n→List Read)(readC:Link m→List Read)(lo hi:ℝ)(y:NativeSite m)
    (D:(((Link n⊕Link m)×Fin 3)→ℝ)→L[ℝ]ℝ)
    (hD:HasFDerivAt (actualOldNativeDirectDualPhysicalScalar432 L hL hn cutF cutC η K a readF readX readC lo hi y) D 0):
    D=0:=
  actualOldNativeInvariantColorFDerivZero432 _ D hD
    (actualOldNativeDirectDualPhysicalScalarPiGauge432 L hL hn cutF cutC η K a readF readX readC lo hi y)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectDualPhysicalScalarFirstZero432
