import ActualPortTargetShapeLocalCoeff432
import ActualPortLocalContactTransport432
import ActualPortNativeProperShapeChargeSpin432
/-! The actual proper local coefficient matrix preserves the SAME
physical C(q,p) contact exactly. Thus the arbitrary ordinary local
constant correction under shape vanishes, no hidden additive shift
or independent local phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
def actualPortShapeLocalChargeMatrix432:Op ActualPortLocalIndex432:=
  actualPortTargetChargeLight432 ⊗ₖ (1:Op (Fin 3))
theorem actualPortShapeLocalChargeEntry432(x:Site N)(p q:ActualPortLocalIndex432):
    actualPortAuxPhysicalCharge432 N (x,q.1,q.2) (x,p.1,p.2)=
      actualPortShapeLocalChargeMatrix432 q p:=by
  simp [actualPortAuxPhysicalCharge432,spin,jump_apply,actualPortShapeLocalChargeMatrix432]

theorem actualPortShapeLocalCharge432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(d x:Site N):
    let M:=actualPortShapeLocalMatrix432 a S d x
    M*actualPortShapeLocalChargeMatrix432*Mᵀ=actualPortShapeLocalChargeMatrix432:=by
  intro M
  unfold M actualPortShapeLocalMatrix432 actualPortShapeLocalChargeMatrix432
  simp only [Matrix.transpose_smul,←Matrix.kroneckerMap_transpose,Matrix.transpose_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,op_kron_mul,one_mul,mul_one,
    actualPortNativeProperSpinCharge432 a.s S h,actualPortShapeLocalFactorSquare432 a d x,one_smul]

theorem actualPortShapeLocalContact432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(d x:Site N)
    (D:ActualPortLocalPolyCoeff432):
    actualPortGeneralContactScalar432 ((Tofu a N) x) (actualPortShapeLocalPoly432 a S d x D)=
      actualPortGeneralContactScalar432 x D:=by
  unfold actualPortGeneralContactScalar432 actualPortShapeLocalPoly432
  simp only [actualPortShapeLocalChargeEntry432]
  rw [actualPortLocalContactTransport432,actualPortShapeLocalCharge432 a S h d x]

theorem actualPortShapeLocalConstNoShift432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(d x:Site N)
    (D:ActualPortLocalConstCoeff432):
    actualPortShapeLocalConst432 a S d x D=(D.1,actualPortShapeLocalPoly432 a S d x D.2):=by
  change (D.1 + actualPortGeneralContactScalar432 x D.2 - actualPortGeneralContactScalar432 ((Tofu a N) x) (actualPortShapeLocalPoly432 a S d x D.2), _)=_
  rw [actualPortShapeLocalContact432 a S h d x]
  simp
end
end Paper
#print axioms Paper.actualPortShapeLocalChargeEntry432
#print axioms Paper.actualPortShapeLocalCharge432
#print axioms Paper.actualPortShapeLocalContact432
#print axioms Paper.actualPortShapeLocalConstNoShift432
