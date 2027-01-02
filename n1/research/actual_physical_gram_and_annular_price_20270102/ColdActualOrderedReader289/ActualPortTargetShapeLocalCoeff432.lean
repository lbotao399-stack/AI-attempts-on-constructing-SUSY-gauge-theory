import ActualPortTargetShapeLocalMatrix432
import ActualPortLocalPolynomialTransport432
/-! Literal actual proper-shape transform of arbitrary local physical
linear/quadratic/constant descriptors on same selected AP seam.
One explicit site Tofu x and actual spin-color matrix. Ordinary
contact correction is the exact old/new local charge difference;
its cancellation by actual charge congruence is a separate lemma. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
def actualPortShapeLocalPoly432(a:Shape)(S:UNI SpinIdx)(d x:Site N)(D:ActualPortLocalPolyCoeff432):ActualPortLocalPolyCoeff432:=
  let M:=actualPortShapeLocalMatrix432 a S d x
  ⟨fun i=>∑p,D.linear p*M p i,
    fun i j=>∑p,∑q,D.quadratic p q*M p i*M q j⟩
def actualPortShapeLocalConst432(a:Shape)(S:UNI SpinIdx)(d x:Site N)(D:ActualPortLocalConstCoeff432):ActualPortLocalConstCoeff432:=
  let D':=actualPortShapeLocalPoly432 a S d x D.2
  (D.1+actualPortGeneralContactScalar432 x D.2-
    actualPortGeneralContactScalar432 ((Tofu a N) x) D',D')

theorem actualPortShapeLocalPre432(a:Shape)(S:UNI SpinIdx)(d x:Site N)(D:ActualPortLocalPolyCoeff432):
    ExteriorAlgebra.map (actualPortNativeShapeRealCut432 N a S d).valᵀ.toLin'
      (actualPortGeneralPreSigmaLocal432 x D)=
      actualPortGeneralPreSigmaLocal432 ((Tofu a N) x) (actualPortShapeLocalPoly432 a S d x D):=by
  unfold actualPortGeneralPreSigmaLocal432 actualPortShapeLocalPoly432
  simp only [map_add,map_sum,map_smul,map_mul,actualPortShapeLocalGenerator432]
  rw [actualPortLocalLinearTransport432,actualPortLocalQuadraticTransport432]

theorem actualPortShapeLocalOrdinary432(a:Shape)(S:UNI SpinIdx)(d x:Site N)(D:ActualPortLocalConstCoeff432):
    ExteriorAlgebra.map (actualPortNativeShapeRealCut432 N a S d).valᵀ.toLin'
      (actualPortGeneralConstOrdinary432 x D)=
      actualPortGeneralConstOrdinary432 ((Tofu a N) x) (actualPortShapeLocalConst432 a S d x D):=by
  rw [actualPortGeneralConstOrdinarySplit432,actualPortGeneralConstOrdinarySplit432,
    map_add,map_smul,map_one,actualPortShapeLocalPre432]
  unfold actualPortShapeLocalConst432
  simp only
  congr 2
  ring

def actualPortShapeLocalRoster432(a:Shape)(S:UNI SpinIdx)(d:Site N)
    (w:List (Site N×ActualPortLocalConstCoeff432)):=
  w.map fun e=>((Tofu a N) e.1,actualPortShapeLocalConst432 a S d e.1 e.2)

theorem actualPortShapeLocalRosterSeparated432(a:Shape)(S:UNI SpinIdx)(d:Site N)
    (w:List (Site N×ActualPortLocalConstCoeff432))(hw:(w.map Prod.fst).Nodup):
    ((actualPortShapeLocalRoster432 a S d w).map Prod.fst).Nodup:=by
  simpa [actualPortShapeLocalRoster432,List.map_map,Function.comp_def] using hw.map (Tofu a N).injective

theorem actualPortShapeLocalRosterOrdinary432(a:Shape)(S:UNI SpinIdx)(d:Site N)
    (w:List (Site N×ActualPortLocalConstCoeff432)):
    ExteriorAlgebra.map (actualPortNativeShapeRealCut432 N a S d).valᵀ.toLin'
      ((w.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod)=
      (((actualPortShapeLocalRoster432 a S d w).map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod):=by
  induction w with
  | nil=>simp [actualPortShapeLocalRoster432]
  | cons e w ih=>
    simp only [actualPortShapeLocalRoster432,List.map_cons,List.prod_cons] at ih ⊢
    rw [map_mul,actualPortShapeLocalOrdinary432,ih]
end
end Paper
#print axioms Paper.actualPortShapeLocalPre432
#print axioms Paper.actualPortShapeLocalOrdinary432
#print axioms Paper.actualPortShapeLocalRosterSeparated432
#print axioms Paper.actualPortShapeLocalRosterOrdinary432
