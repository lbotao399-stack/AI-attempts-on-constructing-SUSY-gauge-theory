import ActualPaperNativeOriginalEnvelopeComposition432
import ActualPaperNativeOriginalCarrierPrimitiveEval432
/-! Exact original finite tank operator continuous in spar projection
and board exterior coefficients, followed by actual relV, betaL and
original denZ. Primitive envelopes remain explicit. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.CF.Rush YM.CF.Drapes YM.CF.Vault YM.Tree YM.Lattice YM.RG YM.Wilson MeasureTheory Function Matrix Finset
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
local instance (I:Type)[Fintype I][DecidableEq I]:MeasurableSpace (Op I):=borel _
local instance (I:Type)[Fintype I][DecidableEq I]:BorelSpace (Op I):=⟨rfl⟩
local instance (I:Type)[Fintype I][DecidableEq I]:MeasurableSpace (FC I):=borel _
local instance (I:Type)[Fintype I][DecidableEq I]:BorelSpace (FC I):=⟨rfl⟩
theorem actualPaperNativeOriginalTankContinuous432(I:Type)[Fintype I][LinearOrder I]:
    Continuous (Function.uncurry (tank (I:=I))):=by
  have hv (S:List (LeanV I)):Continuous (fun x:Op I=>(S.map (drawT x)).prod):=by
    induction S with
    | nil=>exact continuous_const
    | cons a S ih=>
      refine Continuous.mul ?_ ih
      unfold drawT
      split
      · exact continuous_finsetSum _ fun i _=>((continuous_const.sub continuous_id).matrix_elem _ _).smul continuous_const
      · exact continuous_finsetSum _ fun i _=>((show Continuous (cc (n:=I)) from by unfold cc;fun_prop).matrix_elem _ _).smul continuous_const
  refine continuous_finsetSum _ fun i _=>(((continuous_subtype_val.comp (continuous_snd (X:=Op I))).matrix_elem _ _).smul ((hv _).comp continuous_fst))
variable {m B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N"=>Scree.mid m B
theorem actualPaperNativeOriginalDenZPrimitiveEnvelope432(R:GramM N)(P:Grasp Y B e)(A:Loom N)
    (hB:RG.Envelope R.board)(hβ:RG.Envelope (R.betaL A))
    (hP:RG.Envelope (fun V:Orbit N=>spar j R.J.M (A V)))
    (hV:RG.Envelope (fun V:Orbit N=>relV P R.J (A V))):
    RG.Envelope (denZ R P A):=by
  let F:=fun V:Orbit N=>spar j R.J.M (A V)
  let W:=fun V:Orbit N=>relV P R.J (A V)
  let H:=fun V:Orbit N=>tank (F V) (R.board V)
  have hH:RG.Envelope H:=actualPaperNativeEnvelopeComp432 _ (actualPaperNativeEnvelopeProd432 F R.board hP hB) _
    (actualPaperNativeOriginalTankContinuous432 (Single N))
  have hW:=actualPaperNativeEnvelopeComp432 _ (actualPaperNativeEnvelopeProd432 H W hH hV)
    (fun p:FC (Single N)×Phys N=>acts p.1 p.2)
    ((acts_cont.comp continuous_fst).clm_apply continuous_snd)
  have hn:=actualPaperNativeEnvelopeComp432 _ hβ Complex.exp Complex.continuous_exp
  exact actualPaperNativeEnvelopeComp432 _ (actualPaperNativeEnvelopeProd432 _ _ hn hW)
    (fun p:ℂ×Phys N=>p.1 • p.2) (continuous_fst.smul continuous_snd)
end
end Paper
#print axioms Paper.actualPaperNativeOriginalTankContinuous432
#print axioms Paper.actualPaperNativeOriginalDenZPrimitiveEnvelope432
