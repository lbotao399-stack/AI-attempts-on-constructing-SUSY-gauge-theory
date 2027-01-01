import ActualOldFrameExpGauge432
import ActualOldNativeStepJetGauge432
import ActualProtectedRecordGeometryCore432

/-! Literal actual frame physical path matrix from
ActualPhysicalStationaryFrame432, exact split. True positive
and predecessor inverse reads and common input color rotation. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

abbrev ActualFrameInput (n:ℕ):=Link n×Fin 3→ℝ

def actualFrameStepMatrix (Ubar:Config n)(a:ActualFrameInput n)(x:Site n)(s:Step):Mat2:=
  match s with
  | .inl j=>actualFrameExp (fun c=>a ((x,j),c))*fundamental (Ubar (x,j))
  | .inr j=>fundamental ((Ubar (retreat x j,j))⁻¹)*
      actualFrameExp (fun c=>-a ((retreat x j,j),c))

def actualFramePathMatrix (Ubar:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step):Mat2:=
  match p with
  | []=>1
  | s::q=>actualFrameStepMatrix Ubar a x s*actualFramePathMatrix Ubar a (stepEnd x s) q

def actualOldFrameInputGauge432(g:Site n→SU2)(a:ActualFrameInput n):ActualFrameInput n:=
  fun e=>actualOldRootColorRotate432 (g e.1.1) (fun c=>a (e.1,c)) e.2

theorem actualOldRootColorRotateNeg432(u:SU2)(a:Fin 3→ℝ):
    (fun c=>-actualOldRootColorRotate432 u a c)=actualOldRootColorRotate432 u (fun c=>-a c):=by
  funext c
  simp [actualOldRootColorRotate432,Finset.sum_neg_distrib]

theorem actualOldFrameStepMatrixGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)(x:Site n)(s:Step):
    actualFrameStepMatrix (actualOldJetGaugeField432 g U) (actualOldFrameInputGauge432 g a) x s=
      fundamental (g x)*actualFrameStepMatrix U a x s*fundamental ((g (stepEnd x s))⁻¹):=by
  cases s with
  | inl j=>
    simp only [actualFrameStepMatrix,stepEnd,actualOldJetGaugeField432,
      actualOldFrameInputGauge432,fund_mul]
    rw [actualOldFrameExpGauge432]
    rw [show fundamental (g x)*actualFrameExp (fun c=>a ((x,j),c))*fundamental (g x)⁻¹*
      (fundamental (g x)*fundamental (U (x,j))*fundamental (g (advance x j))⁻¹)=
      fundamental (g x)*actualFrameExp (fun c=>a ((x,j),c))*(fundamental (g x)⁻¹*fundamental (g x))*
        fundamental (U (x,j))*fundamental (g (advance x j))⁻¹ by noncomm_ring,
      actualOldFundProductInv432,mul_one]
    noncomm_ring
  | inr j=>
    simp only [actualFrameStepMatrix,stepEnd,actualOldJetGaugeField432,actualOldFrameInputGauge432,
      mul_inv_rev,inv_inv,advance_retreat,fund_mul,actualOldRootColorRotateNeg432]
    rw [actualOldFrameExpGauge432]
    rw [show fundamental (g x)*(fundamental (U (retreat x j,j))⁻¹*fundamental (g (retreat x j))⁻¹)*
      (fundamental (g (retreat x j))*actualFrameExp (fun c=>-a ((retreat x j,j),c))*fundamental (g (retreat x j))⁻¹)=
      fundamental (g x)*fundamental (U (retreat x j,j))⁻¹*
      (fundamental (g (retreat x j))⁻¹*fundamental (g (retreat x j)))*
      actualFrameExp (fun c=>-a ((retreat x j,j),c))*fundamental (g (retreat x j))⁻¹ by noncomm_ring,
      actualOldFundProductInv432,mul_one]
    noncomm_ring

theorem actualOldFramePathMatrixGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step):
    actualFramePathMatrix (actualOldJetGaugeField432 g U) (actualOldFrameInputGauge432 g a) x p=
      fundamental (g x)*actualFramePathMatrix U a x p*fundamental ((g (endSigned x p))⁻¹):=by
  induction p generalizing x with
  | nil=>simp [actualFramePathMatrix,endSigned,actualOldFundInvProduct432]
  | cons s p ih=>
    simp only [actualFramePathMatrix,endSigned,actualOldFrameStepMatrixGauge432,ih]
    rw [show
      (fundamental (g x)*actualFrameStepMatrix U a x s*fundamental (g (stepEnd x s))⁻¹)*
      (fundamental (g (stepEnd x s))*actualFramePathMatrix U a (stepEnd x s) p*
        fundamental (g (endSigned (stepEnd x s) p))⁻¹)=
      fundamental (g x)*actualFrameStepMatrix U a x s*
      (fundamental (g (stepEnd x s))⁻¹*fundamental (g (stepEnd x s)))*
      actualFramePathMatrix U a (stepEnd x s) p*fundamental (g (endSigned (stepEnd x s) p))⁻¹ by noncomm_ring,
      actualOldFundProductInv432,mul_one]
    noncomm_ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFramePathMatrixGauge432
