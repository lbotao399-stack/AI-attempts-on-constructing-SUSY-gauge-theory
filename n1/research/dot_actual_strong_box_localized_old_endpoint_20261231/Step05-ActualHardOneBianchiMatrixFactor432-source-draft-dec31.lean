import Step05ActualHardOneBianchiTensorFactor432
import ActualHistoryBianchiMatrixLift432

/-! Exact matrix read-back of the actual one-Bianchi lift. The
raw actual F=(E+A0^sharp)/2 is the native hard primitive; signed
and ordinary-real averaging preserve factorization separately. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix

def actualHardOneBianchiEMatrix432 (p:HistMomentum):Matrix HistThree HistTwo ℂ:=
  fun I J=>actualHardOneBianchiETensor432 p I.val J.val
def actualHardOneBianchiA0Matrix432 (p:HistMomentum):Matrix HistTwo HistThree ℂ:=
  fun I J=>actualHardOneBianchiA0Tensor432 p I.val J.val

theorem actualHardOneBianchiEMatrixRead432 (p:HistMomentum)(I J:HistTwo):
    histContractTarget (-1) actualHardOneBianchiETensor432 p I.val J.val=
      (histDnextStar 2 p*actualHardOneBianchiEMatrix432 p) I J:=by
  symm
  rw [Matrix.mul_apply]
  exact actualHistExteriorMatrixContractSharp432 2 p I
    (fun K=>actualHardOneBianchiEMatrix432 p K J)
    (fun K=>actualHardOneBianchiETensor432 p K J.val) (fun K=>rfl)

theorem actualHardOneBianchiA0MatrixRead432 (p:HistMomentum)(I J:HistTwo):
    histContractSource 1 actualHardOneBianchiA0Tensor432 p I.val J.val=
      (actualHardOneBianchiA0Matrix432 p*histDnext 2 p) I J:=by
  symm
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (actualHardOneBianchiA0Matrix432 p I _)]
  exact actualHistExteriorMatrixContract432 2 p J
    (fun K=>actualHardOneBianchiA0Matrix432 p I K)
    (fun K=>actualHardOneBianchiA0Tensor432 p I.val K) (fun K=>rfl)

theorem actualHardOneBianchiMatrixUnsym432
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)(h0:(0:HistMomentum)∈D)
    (ha:ActualHistTensorAnalytic432 D actualHardDeltaTensor432)
    (hz:actualHardDeltaMetric 0=0)
    (hMixed:∀p∈D,histD1star p*actualHardDeltaMetric p*histD1 p=0)
    (p:HistMomentum)(hp:p∈D):
    histDnextStar 2 p*actualHardOneBianchiEMatrix432 p+
      actualHardOneBianchiA0Matrix432 p*histDnext 2 p=actualHardDeltaMetric p:=by
  ext I J
  have hh:=(actualHardOneBianchiTensorFactor432 D hDom h0 ha hz hMixed).2.2.2.2
    p hp I.val J.val
  rw [actualHardOneBianchiEMatrixRead432,actualHardOneBianchiA0MatrixRead432] at hh
  simpa [actualHardDeltaTensor432,histEmbedExteriorMatrix,I.property,J.property] using hh

theorem actualHardOneBianchiRawRead432 (p:HistMomentum):
    actualHardOneBianchiRawPrimitive p=
      (1/2:ℂ)•(actualHardOneBianchiEMatrix432 p+
        (actualHardOneBianchiA0Matrix432 (-p))ᵀ):=by
  ext I J
  simp [actualHardOneBianchiRawPrimitive,actualHardOneBianchiEMatrix432,
    actualHardOneBianchiA0Matrix432,actualHardOneBianchiETensor432,
    actualHardOneBianchiResidueTensor432,actualHardOneBianchiA0Tensor432,
    actualHardOneBianchiBprimeTensor432,actualHardOneBianchiD0Tensor432,
    actualHardOneBianchiCTensor432,actualHardOneBianchiBTensor432,actualHardDeltaTensor432,
    div_eq_mul_inv]
  ring

theorem actualHardOneBianchiRawFactor432
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)(h0:(0:HistMomentum)∈D)
    (ha:ActualHistTensorAnalytic432 D actualHardDeltaTensor432)
    (hz:actualHardDeltaMetric 0=0)
    (hMixed:∀p∈D,histD1star p*actualHardDeltaMetric p*histD1 p=0)
    (p:HistMomentum)(hp:p∈D)(hn:-p∈D)
    (hd:(histDnext 2 (-p))ᵀ=histDnextStar 2 p)
    (hdn:(histDnextStar 2 (-p))ᵀ=histDnext 2 p)
    (hΔ:(actualHardDeltaMetric (-p))ᵀ=actualHardDeltaMetric p):
    histDnextStar 2 p*actualHardOneBianchiRawPrimitive p+
      (actualHardOneBianchiRawPrimitive (-p))ᵀ*histDnext 2 p=
        actualHardDeltaMetric p:=by
  have hh:=actualHardOneBianchiMatrixUnsym432 D hDom h0 ha hz hMixed p hp
  have hn':=actualHardOneBianchiMatrixUnsym432 D hDom h0 ha hz hMixed (-p) hn
  have ht:=congrArg Matrix.transpose hn'
  rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,hd,hdn,hΔ] at ht
  simp_rw [actualHardOneBianchiRawRead432]
  simp only [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,neg_neg,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  calc
    _=(1/2:ℂ)•((histDnextStar 2 p*actualHardOneBianchiEMatrix432 p+
        actualHardOneBianchiA0Matrix432 p*histDnext 2 p)+
      (histDnextStar 2 p*(actualHardOneBianchiA0Matrix432(-p))ᵀ+
        (actualHardOneBianchiEMatrix432(-p))ᵀ*histDnext 2 p)):=by
      simp only [smul_add];abel
    _=_:=by rw [hh,show histDnextStar 2 p*(actualHardOneBianchiA0Matrix432 (-p))ᵀ+
      (actualHardOneBianchiEMatrix432 (-p))ᵀ*histDnext 2 p=actualHardDeltaMetric p from
      by simpa [add_comm] using ht];simp [←two_smul ℂ]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardOneBianchiRawFactor432
