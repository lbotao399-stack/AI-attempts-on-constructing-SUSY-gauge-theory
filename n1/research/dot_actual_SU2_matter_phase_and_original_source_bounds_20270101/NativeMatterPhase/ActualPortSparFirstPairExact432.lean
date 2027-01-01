import ActualPortNativeProjectionPairExact432
import YM.CF.Brace.Quartz
import YM.CF.Paige.Grasp
/-! True first-male original spar and fixed postC inherit exact pairing
intertwining from literal anticut native spectral projector. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase Matrix
noncomputable section
set_option maxHeartbeats 700000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}

theorem actualPortSparFirstPairExact432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    spar j firstM U*postC X=postC X*cc (spar j firstM U):=by
  rw [frame_init P.topB P.baseY (P.couture k firstM) hU]
  let N:=CSide m B
  let v:Site N→Vect:=hook X ∘ node
  have hP:=actualPortNativeProjectionPairExact432 N (northZ m B) (links U) v
    (fun i=>hookN X (node i)) (plaq_lens P.baseY hU)
  change Phase.lens m B (northZ m B) U*Cfield v=Cfield v*cc (Phase.lens m B (northZ m B) U) at hP
  unfold postC spotC portW
  simp only [Equiv.symm_symm]
  change (Phase.lens m B (northZ m B) U).submatrix (helix N) (helix N)*(Cfield v).submatrix (helix N) (helix N)=
    (Cfield v).submatrix (helix N) (helix N)*cc ((Phase.lens m B (northZ m B) U).submatrix (helix N) (helix N))
  rw [Matrix.submatrix_mul_equiv]
  rw [show cc ((Phase.lens m B (northZ m B) U).submatrix (helix _) (helix _))=
    (cc (Phase.lens m B (northZ m B) U)).submatrix (helix _) (helix _) from rfl,
    Matrix.submatrix_mul_equiv,hP]
end
end Paper
#print axioms Paper.actualPortSparFirstPairExact432
