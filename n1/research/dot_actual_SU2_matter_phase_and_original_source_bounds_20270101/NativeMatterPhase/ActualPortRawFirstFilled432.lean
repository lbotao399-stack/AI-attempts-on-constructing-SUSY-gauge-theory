import ActualPortSparFirstPairExact432
import ActualPortConstantPairHumLight432
import ActualPortFilledConstantUnit432
import YM.CF.Spire.Stand
/-! Final actual SU(2) source-body startup state with genuine firstMale
anticut and fixed native pairing, no remaining reference phase or
normalization factor. Heavy original name rebind remains a separate
coimport receipt. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
noncomputable section
set_option maxHeartbeats 700000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}

theorem actualPortRawFirstFilled432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    actualPortChangeMLight432 P U firstM=filled (spar j firstM U) (postC X):=by
  rw [actualPortChangeMConstantPair432 P k firstM U hU X]
  exact actualPortSizedFilledConstant432 _ _
    (frame_first P.topB P.baseY (P.couture k firstM) hU)
    (starC (hook X ∘ node) (fun i=>hookN X (node i)))
    (LxxX X).2
    (actualPortSparFirstPairExact432 P k U hU X)

theorem actualPortPostCReal432(N:Side)(X:Stun N):cc (postC X)=postC X:=by
  have hpair:cc SU.Pair.pairing=SU.Pair.pairing:=by
    rw [cc,SU.Pair.pairing_star,SU.Pair.pairing_trans]
  have hfield:cc (Cfield (hook X ∘ node))=Cfield (hook X ∘ node):=by
    unfold Cfield
    rw [jump_cc]
    congr 1
    funext i
    unfold localPair SU.Pair.fullM SU.Pair.pairM
    rw [op_cc_kron,spinJ_real,op_cc_kron,cc_one,hpair]
  unfold postC spotC portW
  simp only [Equiv.symm_symm]
  rw [show cc ((Cfield (hook X ∘ node)).submatrix (helix N) (helix N))=
    (cc (Cfield (hook X ∘ node))).submatrix (helix N) (helix N) from rfl,hfield]
end
end Paper
#print axioms Paper.actualPortRawFirstFilled432
#print axioms Paper.actualPortPostCReal432
