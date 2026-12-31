import ActualOldFirstWilsonStationaryGerm432
import ActualFirstStationaryMeasuredTensor432
import ActualOrdinaryCumulativeHeldPhysical432

/-! Original OLD first numerical Gout. Use the actual ordinary
single-grid stationary field from the Wilson tree germ. The first
bare occupied graph constructor is geometric N→M and reads the
actual bare overlap sign for any N, so it applies here without
hard-two lift. The incoming graph is zero. This direct producer
contains no independently supplied numerical G coefficients.
The actual full curvature incidence/endpoint path label and
periodic lift shape receipts remain named. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
variable {N M:ℕ+}{Read I:Type}[Fintype I][Nonempty I][DecidableEq I]

variable (step:ActualOrdinaryHistoryStep)
  (D:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
  (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(T:ActualStationaryPaperTree N)
  (η K a:ℝ)(readX:(Paper.Lattice N×Fin 4)→List Read)
  (readC:(Paper.Lattice M×Fin 4)→List Read)

def actualOldFirstStationaryGraph432
    (G:FirstStationaryPotential M→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (B:FirstStationaryPotential M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  firstStationaryRelativeGraph step.L (step.J-1) step.hL
    (actualOldFirstWilsonFineGerm step D cutF T) actualOrdinaryStationaryCoarseGerm
    cutF cutC η K a readX readC G B

/-- The first derivative of the actual physical bare graph evaluated
on the actual old stationary germ, divided into true lifted
coarse endpoint routes. Remove the same AP character before the
periodic coefficient fit. -/
def actualOldFirstStationaryY1
    (shape:∀B i j,
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC
        (fun _=>ActualCountableColorPath.zero) 0).Path i j ≃
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC
        (fun _=>ActualCountableColorPath.zero) B).Path i j):
    ActualStationaryGraphTensor M 1:=
  firstStationaryMeasuredY1 step.L (step.J-1) step.hL
    (actualOldFirstWilsonFineGerm step D cutF T) actualOrdinaryStationaryCoarseGerm
    cutF cutC η K a readX readC shape

def actualOldFirstStationaryG1
    (inc:ActualStationaryAxisIncidence M)
    (Key:SpinSite M→SpinSite M→Type)
    (decode:∀i j,Key i j→ActualStationaryGraphDegreeKey M 1 inc i j)
    (shape:∀B i j,
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC
        (fun _=>ActualCountableColorPath.zero) 0).Path i j ≃
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC
        (fun _=>ActualCountableColorPath.zero) B).Path i j)
    (B:FirstStationaryPotential M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualStationaryAveragedDegreeBank inc Key decode
    (actualOrdinaryStationaryCoarseGerm B) cutC
    (actualOldFirstStationaryY1 step D cutF cutC T η K a readX readC shape)
    readC step.L a

/-- The degree-two residual reads the actual G1 inserted on
the SAME exp B coarse field; H(B) varies inside the graph,
not held to H(0). -/
def actualOldFirstStationaryResidual2
    (inc:ActualStationaryAxisIncidence M)
    (Key:SpinSite M→SpinSite M→Type)
    (decode:∀i j,Key i j→ActualStationaryGraphDegreeKey M 1 inc i j)
    (shape1:∀B i j,
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC
        (fun _=>ActualCountableColorPath.zero) 0).Path i j ≃
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC
        (fun _=>ActualCountableColorPath.zero) B).Path i j)
    (shape2:∀B i j,
      let G:=actualOldFirstStationaryG1 step D cutF cutC T η K a readX readC inc Key decode shape1
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC G 0).Path i j ≃
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC G B).Path i j):
    ActualStationaryGraphTensor M 2:=
  firstStationaryMeasuredResidual2 step.L (step.J-1) step.hL
    (actualOldFirstWilsonFineGerm step D cutF T) actualOrdinaryStationaryCoarseGerm
    cutF cutC η K a readX readC
    (actualOldFirstStationaryG1 step D cutF cutC T η K a readX readC inc Key decode shape1) shape2

/-- Direct actual Gout record: both numerical curvature tensors
are measured from the genuine old first stationary field, never
provided as free matrices by the caller. -/
def actualOldFirstStationaryGout
    (inc:ActualStationaryAxisIncidence M)
    (Key1 Key2:SpinSite M→SpinSite M→Type)
    (decode1:∀i j,Key1 i j→ActualStationaryGraphDegreeKey M 1 inc i j)
    (decode2:∀i j,Key2 i j→ActualStationaryGraphDegreeKey M 2 inc i j)
    (shape1:∀B i j,
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC
        (fun _=>ActualCountableColorPath.zero) 0).Path i j ≃
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC
        (fun _=>ActualCountableColorPath.zero) B).Path i j)
    (shape2:∀B i j,
      let G:=actualOldFirstStationaryG1 step D cutF cutC T η K a readX readC inc Key1 decode1 shape1
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC G 0).Path i j ≃
      (actualOldFirstStationaryGraph432 step D cutF cutC T η K a readX readC G B).Path i j):
    ActualOrdinaryStationaryData M where
  inc:=inc
  key1:=Key1
  key2:=Key2
  decode1:=decode1
  decode2:=decode2
  G1:=actualOldFirstStationaryY1 step D cutF cutC T η K a readX readC shape1
  G2:=actualOldFirstStationaryResidual2 step D cutF cutC T η K a readX readC inc Key1 decode1 shape1 shape2

/-- Literal old first scalar curvature tensor Rout, equals
negative log-Gram second derivative because the original incoming
Iin is zero. The actual diagonal parent and signed AP removal
are those of the same N→M bare graph contour. -/
def actualOldFirstStationaryRout2
    (lo hi:ℝ)
    (shape:∀B i,((firstStationaryContour step.L (step.J-1) step.hL
      (actualOldFirstWilsonFineGerm step D cutF T) actualOrdinaryStationaryCoarseGerm
      cutF cutC η K a readX readC 0).bank 0).Path i i ≃
      ((firstStationaryContour step.L (step.J-1) step.hL
      (actualOldFirstWilsonFineGerm step D cutF T) actualOrdinaryStationaryCoarseGerm
      cutF cutC η K a readX readC B).bank 0).Path i i)
    (flatShape:∀i,((firstStationaryContour step.L (step.J-1) step.hL
      (actualOldFirstWilsonFineGerm step D cutF T) actualOrdinaryStationaryCoarseGerm
      cutF cutC η K a readX readC 0).bank 0).Path i i ≃
      ((firstStationaryContourFlat (N:=N)(M:=M) step.L (step.J-1) step.hL
        cutF cutC η K a readX readC).bank 0).Path i i):
    ActualStationaryScalarTensor M:=
  firstStationaryMeasuredScalar2 step.L (step.J-1) step.hL
    (actualOldFirstWilsonFineGerm step D cutF T) actualOrdinaryStationaryCoarseGerm
    cutF cutC η K a readX readC lo hi shape flatShape

end Step17Source.Occupied.Marked
