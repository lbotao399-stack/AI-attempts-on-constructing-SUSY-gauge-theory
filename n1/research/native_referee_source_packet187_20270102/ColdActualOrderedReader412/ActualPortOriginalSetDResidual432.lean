import ActualPortHollowFullTank432
import ActualPortNativeFirstFilledNorm432
/-! Exact original Gully.Fibre setD body on the actual Guard raw
configuration and true firstMale spectral projector. Both original
reference and initial filled ket have norm one. The actual full
Cipher residue is retained in the resulting relative local price.
No bound on the residue is asserted. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Scree YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.Lattice Matrix Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N" => CSide m B
def actualPortOriginalSetDRead432(P:Grasp Y B e)(U:Skin m B)(V:Cipher N)(M:FC (Single N)):ℂ:=
    inner ℂ (mateK N) (acts M (acts (tank (spar j firstM U) (exp V)) (changeM P U firstM)))
theorem actualPortOriginalSetDResidual432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)(V:Cipher N)(M:FC (Single N)):
    let A:=spar j firstM U
    let hA:IsStarProjection A:=frame_first P.topB P.baseY (P.couture hp firstM) hU
    ‖actualPortOriginalSetDRead432 P U V M-
      actualPortOriginalSetDRead432 P U (hollow (pane V)) M‖≤
      ‖Complex.exp (pane V)‖*(‖M‖*‖exp ((nursery A hA).cook (V-hollow (pane V)))-1‖):=by
  intro A hA
  unfold actualPortOriginalSetDRead432
  have H:=actualPortHollowFullReadBound432 A hA V M (changeM P U firstM) (mateK N)
  rw [actualPortNativeFirstFilledNorm432 P hp X U hU,(tickB N).2,mul_one,one_mul] at H
  exact H
end
end Paper
#print axioms Paper.actualPortOriginalSetDResidual432
