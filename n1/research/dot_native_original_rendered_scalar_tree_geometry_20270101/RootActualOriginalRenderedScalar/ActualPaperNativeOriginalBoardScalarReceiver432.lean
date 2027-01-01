import ActualPaperNativeOriginalScalarReset432

/-! Original native DenZ receiver for scalar extraction from a rendered
board. The exact original board factor (as supplied by the physical
render theorem) is an explicit premise; the same original current
interest and complete channel contribution are retained. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1600000

theorem actualPaperNativeOriginalTankSmul432{I:Type*}[Fintype I][LinearOrder I]
    (A:Op I)(x y:ribbon I)(c:ℂ)(h:x.val=c • y.val): tank A x=c • tank A y:=by
  unfold tank
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h,crumb_scale,mul_smul]

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N" => CSide m B

/-- Move precisely an independently supplied common board scalar into
the original v term, without removing any physical channel component. -/
theorem actualPaperNativeOriginalBoardScalarReceiver432
    (R S:GramM N)(z:ℂ)(P:Grasp Y B e)(A:Loom N)(V:Orbit N)
    (hJ:R.J=S.J)(hBeta:R.betaL A V=S.betaL A V)
    (hBoard:(R.board V).val=Complex.exp z • (S.board V).val):
    denZ R P A V=denZ (actualPaperNativeOriginalScalarReset432 S z) P A V:=by
  rw [actualPaperNativeOriginalResetDen432]
  unfold denZ
  rw [hJ,hBeta,actualPaperNativeOriginalTankSmul432 _ _ _ _ hBoard,act_smul,smul_comm]

theorem actualPaperNativeOriginalBoardScalarPartition432
    (R S:GramM N)(z:ℂ)(P:Grasp Y B e)(A:Loom N)
    (hJ:R.J=S.J)(hBeta:∀ V,R.betaL A V=S.betaL A V)
    (hBoard:∀ V,(R.board V).val=Complex.exp z • (S.board V).val):
    partitionZ R P A=partitionZ (actualPaperNativeOriginalScalarReset432 S z) P A:=by
  unfold partitionZ
  apply integral_congr_ae
  filter_upwards [] with V
  rw [actualPaperNativeOriginalBoardScalarReceiver432 R S z P A V hJ (hBeta V) (hBoard V)]

end
end Paper
#print axioms Paper.actualPaperNativeOriginalTankSmul432
#print axioms Paper.actualPaperNativeOriginalBoardScalarReceiver432
#print axioms Paper.actualPaperNativeOriginalBoardScalarPartition432
