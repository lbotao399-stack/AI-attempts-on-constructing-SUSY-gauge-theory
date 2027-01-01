import ActualPortNativeProperShape432
import ActualPortSeamCovariance432
import ActualPortMatterSlotFrameReindex432
/-! True native proper shape covariance transported to the exact
real physical target basis and chosen AP cut. The same unitary
is conjugation of the literal native AP-wound mealU by the actual
matter reindex, color basis and seam relocations. No arbitrary
shape action or substitute Wilson matrix. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1100000

def actualPortNativeShapeReindex432 (N:Side)(a:Shape)(S:UNI SpinIdx):UNI (Tx N (Fin 3)):=
  actualIndexReindexUnitary432 (actualPortMatterFieldEquiv432 N) (mealU a S inert N)

def actualPortNativeShapeRealCut432 (N:Side)(a:Shape)(S:UNI SpinIdx)(d:Site N):UNI (Tx N (Fin 3)):=
  let E:=actualPortSeamUnitary432 N (Fin 3) d
  let P:=actualPortColorChange432 N actualPortColorPauliUnitary432
  E*(P*(actualPortNativeShapeReindex432 N a S*(star P*star E)))

variable {N:Side}
theorem actualPortNativeShapeReindexTwist432 (a:Shape)(S:UNI SpinIdx)(A:Op (Model N)):
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (twist (mealU a S inert N) A)=
      twist (actualPortNativeShapeReindex432 N a S) (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) A):=by
  simp only [twist_formula,map_mul,actualIndexReindexStar432]
  rfl

theorem actualPortNativeShapeSymHermitian432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(U:Bkg (More N)):
    twist (actualPortNativeShapeReindex432 N a S) (frame actualPortSymmetricSquareHom432 (links U) (anticut N)).H=
      (frame actualPortSymmetricSquareHom432 (links (stir inert a U)) (anticut N)).H:=by
  rw [←actualPortMatterHermitianReindex432,←actualPortNativeShapeReindexTwist432,
      actualPortNativeProperShapeHermitian432 a S h U,actualPortMatterHermitianReindex432]

theorem actualPortNativeShapeSymGrading432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S):
    twist (actualPortNativeShapeReindex432 N a S) (spin N (Fin 3) grading)=spin N (Fin 3) grading:=by
  rw [←actualPortMatterSpinReindex432,←actualPortNativeShapeReindexTwist432,
      actualPortNativeProperShapeGrading432 (N:=N) a S h,actualPortMatterSpinReindex432]

theorem actualPortNativeShapeRealHermitian432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(U:Bkg (More N))(d:Site N):
    twist (actualPortNativeShapeRealCut432 N a S d) (frame actualPortRealColorHom432 (links U) d).H=
      (frame actualPortRealColorHom432 (links (stir inert a U)) d).H:=by
  unfold actualPortNativeShapeRealCut432
  dsimp only
  simp only [Fock.twin]
  rw [←actualPortSeamHermitian432 d actualPortRealColorHom432 (links U),twist_inv]
  rw [←actualPortColorChangeHermitian432 actualPortColorPauliUnitary432 actualPortSymmetricSquareHom432
    actualPortRealColorHom432 (fun _=>rfl) (links U) (anticut N),twist_inv]
  rw [actualPortNativeShapeSymHermitian432 a S h U]
  rw [actualPortColorChangeHermitian432 actualPortColorPauliUnitary432 actualPortSymmetricSquareHom432
    actualPortRealColorHom432 (fun _=>rfl) (links (stir inert a U)) (anticut N),
    actualPortSeamHermitian432]

theorem actualPortNativeShapeRealGrading432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(d:Site N):
    twist (actualPortNativeShapeRealCut432 N a S d) (spin N (Fin 3) grading)=spin N (Fin 3) grading:=by
  let E:=actualPortSeamUnitary432 N (Fin 3) d
  let P:=actualPortColorChange432 N actualPortColorPauliUnitary432
  have hE:twist E (spin N (Fin 3) grading)=spin N (Fin 3) grading:=actualPortSeamSpin432 d _
  have hP:twist P (spin N (Fin 3) grading)=spin N (Fin 3) grading:=actualPortColorChangeSpin432 _ _
  have hEi:twist (star E) (spin N (Fin 3) grading)=spin N (Fin 3) grading:=by
    have he:=congrArg (twist (star E)) hE
    rw [twist_inv] at he
    exact he.symm
  have hPi:twist (star P) (spin N (Fin 3) grading)=spin N (Fin 3) grading:=by
    have he:=congrArg (twist (star P)) hP
    rw [twist_inv] at he
    exact he.symm
  change twist (E*(P*(actualPortNativeShapeReindex432 N a S*(star P*star E)))) _=_
  simp only [Fock.twin,hEi,hPi,actualPortNativeShapeSymGrading432 a S h,hP,hE]

theorem actualPortNativeShapeMatrixHermitian432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(U:Bkg (More N))(d:Site N):
    twist (actualPortNativeShapeRealCut432 N a S d)
      (frame actualPortTargetMatrixAdjointHom432 (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d).H=
      (frame actualPortTargetMatrixAdjointHom432
        (actualPortTargetFineLink432 (actualPortNativeGaugeField432 (stir inert a U))) d).H:=by
  rw [actualPortTargetMatrixFineFrame432,actualPortTargetMatrixFineFrame432]
  exact actualPortNativeShapeRealHermitian432 a S h U d
end
end Paper
#print axioms Paper.actualPortNativeShapeReindexTwist432
#print axioms Paper.actualPortNativeShapeSymHermitian432
#print axioms Paper.actualPortNativeShapeSymGrading432
#print axioms Paper.actualPortNativeShapeRealHermitian432
#print axioms Paper.actualPortNativeShapeRealGrading432
#print axioms Paper.actualPortNativeShapeMatrixHermitian432
