import ActualPaperNativeOriginalBoardScalarReceiver432

/-! Actual original normalized marked read under an independently
supplied common rendered-board scalar. Both measures and the complete
physical channel are literally the same. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N" => CSide m B

theorem actualPaperNativeOriginalBoardScalarMarked432
    (R S:GramM N)(z:ℂ)(P:Grasp Y B e)(A:Loom N)
    (f:Orbit N→Phys N→L[ℂ]ℂ)
    (hJ:R.J=S.J)(hBeta:∀ V,R.betaL A V=S.betaL A V)
    (hBoard:∀ V,(R.board V).val=Complex.exp z • (S.board V).val):
    actualPaperNativeOriginalLinearMarked432 R P A f=
      actualPaperNativeOriginalLinearMarked432 (actualPaperNativeOriginalScalarReset432 S z) P A f:=by
  unfold actualPaperNativeOriginalLinearMarked432
  apply integral_congr_ae
  filter_upwards [] with V
  rw [actualPaperNativeOriginalBoardScalarReceiver432 R S z P A V hJ (hBeta V) (hBoard V)]

theorem actualPaperNativeOriginalBoardScalarNormalized432
    (R S:GramM N)(z:ℂ)(P:Grasp Y B e)(A:Loom N)
    (f:Orbit N→Phys N→L[ℂ]ℂ)
    (hJ:R.J=S.J)(hBeta:∀ V,R.betaL A V=S.betaL A V)
    (hBoard:∀ V,(R.board V).val=Complex.exp z • (S.board V).val):
    actualPaperNativeOriginalLinearMarked432 R P A f/partitionZ R P A=
      actualPaperNativeOriginalLinearMarked432 S P A f/partitionZ S P A:=by
  rw [actualPaperNativeOriginalBoardScalarMarked432 R S z P A f hJ hBeta hBoard,
    actualPaperNativeOriginalBoardScalarPartition432 R S z P A hJ hBeta hBoard,
    actualPaperNativeOriginalResetRatio432]

end
end Paper
#print axioms Paper.actualPaperNativeOriginalBoardScalarMarked432
#print axioms Paper.actualPaperNativeOriginalBoardScalarNormalized432
