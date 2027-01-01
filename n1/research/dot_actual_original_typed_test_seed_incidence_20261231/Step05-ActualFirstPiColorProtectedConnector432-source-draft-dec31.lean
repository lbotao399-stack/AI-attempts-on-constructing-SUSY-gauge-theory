import Step05ActualFirstPiColorFrameStationarity432
import ActualFirstProtectedPredictorReadAgreement432

/-! Literal same actual ordered protected connector and its
normalization are equivariant under the physical pi-color group.
The stationary-root uniqueness domain and measured row registration
are separate actual source premises. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstPiColorConj432 (a:Fin 3)(A:Mat2):Mat2:=
  fundamental (actualFirstPiColorGroup432 a)*A*
    star (fundamental (actualFirstPiColorGroup432 a))

theorem actualFirstPiColorConjMul432 (a:Fin 3)(A B:Mat2):
    actualFirstPiColorConj432 a (A*B)=
      actualFirstPiColorConj432 a A*actualFirstPiColorConj432 a B:=by
  let G:=fundamental (actualFirstPiColorGroup432 a)
  have hG:star G*G=1:=fund_unitaryL _
  change G*(A*B)*star G=(G*A*star G)*(G*B*star G)
  noncomm_ring [hG]

theorem actualFirstPiColorFrameNegative432 (a:Fin 3)(z:FrameVec I)(x:I):
    (fun c=>-actualFirstPiColorFrameVec432 a z (x,c))=
      (fun c=>actualFirstPiColorSign432 a c*(-z (x,c))):=by
  funext c
  simp [actualFirstPiColorFrameVec432]

theorem actualFirstPiColorProtectedRootFrame432
    (a:Fin 3)(U:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (v:ActualFrameInput n)(z:FrameVec I)(r0 x:I):
    actualFirstProtectedRootFrameMatrix432 (actualFirstPiColorField432 a U)
      root lift σ (actualFirstPiColorInput432 a v)
      (actualFirstPiColorFrameVec432 a z) r0 x=
      actualFirstPiColorConj432 a
        (actualFirstProtectedRootFrameMatrix432 U root lift σ v z r0 x):=by
  unfold actualFirstProtectedRootFrameMatrix432
  rw [actualFirstPiColorFrameNegative432,actualFirstPiColorFrameExp432,
    actualFirstPiColorFrameExp432,actualFirstPiColorFramePath432]
  change actualFirstPiColorConj432 a _*actualFirstPiColorConj432 a _*
    actualFirstPiColorConj432 a _=_
  simp only [actualFirstPiColorConjMul432]

theorem actualFirstPiColorProtectedRootInverse432
    (a:Fin 3)(U:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (v:ActualFrameInput n)(z:FrameVec I)(r0 x:I):
    actualFirstProtectedRootFrameInverse432 (actualFirstPiColorField432 a U)
      root lift σ (actualFirstPiColorInput432 a v)
      (actualFirstPiColorFrameVec432 a z) r0 x=
      actualFirstPiColorConj432 a
        (actualFirstProtectedRootFrameInverse432 U root lift σ v z r0 x):=by
  unfold actualFirstProtectedRootFrameInverse432
  rw [actualFirstPiColorFrameNegative432,actualFirstPiColorFrameExp432,
    actualFirstPiColorFrameExp432,actualFirstPiColorFramePath432]
  change actualFirstPiColorConj432 a _*actualFirstPiColorConj432 a _*
    actualFirstPiColorConj432 a _=_
  simp only [actualFirstPiColorConjMul432]

theorem actualFirstPiColorProtectedConnectorMean432
    (a:Fin 3)(U:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (v:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)
    (L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):
    actualFirstProtectedConnectorMean432 (actualFirstPiColorField432 a U)
      rootL rootR lift σL σR (actualFirstPiColorInput432 a v)
      (actualFirstPiColorFrameVec432 a zL) (actualFirstPiColorFrameVec432 a zR)
      r0 L J axis member=
      actualFirstPiColorConj432 a
        (actualFirstProtectedConnectorMean432 U rootL rootR lift σL σR v
          zL zR r0 L J axis member):=by
  unfold actualFirstProtectedConnectorMean432
  simp only [actualFirstPiColorProtectedRootFrame432,
    actualFirstPiColorProtectedRootInverse432,actualFirstPiColorFramePath432]
  change _=actualFirstPiColorConj432 a _
  simp only [actualFirstPiColorConj432,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  let G:=fundamental (actualFirstPiColorGroup432 a)
  have hG:star G*G=1:=fund_unitaryL _
  noncomm_ring [hG]

theorem actualFirstPiColorNormalizedMean432 (a:Fin 3)(Q:Mat2):
    actualFirstProtectedNormalizedMean432 (actualFirstPiColorConj432 a Q)=
      actualFirstPiColorConj432 a (actualFirstProtectedNormalizedMean432 Q):=by
  let G:=fundamental (actualFirstPiColorGroup432 a)
  have hG:star G*G=1:=fund_unitaryL _
  have he:star (G*Q*star G)*(G*Q*star G)=G*(star Q*Q)*star G:=by
    simp only [star_mul,star_star]
    noncomm_ring [hG]
  have ht:trace (star (G*Q*star G)*(G*Q*star G))=trace (star Q*Q):=by
    rw [he,Matrix.trace_mul_cycle,←Matrix.mul_assoc,hG,Matrix.one_mul]
  unfold actualFirstProtectedNormalizedMean432 actualFirstPiColorConj432
  change _=G*(_ • Q)*star G
  rw [ht,Matrix.mul_smul,Matrix.smul_mul]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPiColorProtectedConnectorMean432
#print axioms Step17Source.Occupied.HardTwo.actualFirstPiColorNormalizedMean432
