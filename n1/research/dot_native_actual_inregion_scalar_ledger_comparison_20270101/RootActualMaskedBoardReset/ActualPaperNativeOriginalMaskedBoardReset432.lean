import ActualPaperNativeOriginalMaskedScalar432
import ActualPaperNativeOriginalBoardScalarMarked432

/-! Actual original regular array scalar extraction. The exact scalar
mask total is kept as a physical function until a constant equality
is supplied. Unmodified force/slip arrays, path, beta, funds, J and
physical field are retained verbatim. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory NormedSpace
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 2000000
variable {n:Side}

def actualPaperNativeOriginalAddMaskedReg432(R:GramM n)(s:Scree.Hub n→Pane n→ℝ):GramM n:=
  {R with F:=R.F+(fun X U=>actualPaperNativeLocusMold432 n (s X U))}

theorem actualPaperNativeOriginalAddMaskedExponent432(R:GramM n)(s:Scree.Hub n→Pane n→ℝ)(V:Orbit n):
    exponentL R.p (actualPaperNativeOriginalAddMaskedReg432 R s).F V.1+
      exponentL R.p R.slip V.1=
        algebraMap ℝ (Cipher n) (actualPaperNativeOriginalMaskedScalarSum432 R.p s V.1)+
          (exponentL R.p R.F V.1+exponentL R.p R.slip V.1):=by
  unfold actualPaperNativeOriginalAddMaskedReg432
  rw [actualPaperNativeOriginalExponentAdd432,actualPaperNativeOriginalMaskedScalarExponent432]
  abel

theorem actualPaperNativeOriginalAddMaskedBoard432(R:GramM n)(s:Scree.Hub n→Pane n→ℝ)(V:Orbit n):
    ((actualPaperNativeOriginalAddMaskedReg432 R s).board V).val=
      (Real.exp (actualPaperNativeOriginalMaskedScalarSum432 R.p s V.1):ℝ) • (R.board V).val:=by
  letI:NormedAlgebra ℚ (Cipher n):=NormedAlgebra.restrictScalars ℚ ℝ (Cipher n)
  unfold GramM.board
  change (exp (exponentL R.p (actualPaperNativeOriginalAddMaskedReg432 R s).F V.1+
      exponentL R.p R.slip V.1)*fueled R.p R.K V).val=_
  rw [actualPaperNativeOriginalAddMaskedExponent432,NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left _ _)]
  let a:=actualPaperNativeOriginalMaskedScalarSum432 R.p s V.1
  let f:ℝ→+*Cipher n:=algebraMap ℝ _
  have hf:Continuous f:=by
    change Continuous (algebraMap ℝ (Cipher n))
    exact continuous_algebraMap ℝ (Cipher n)
  change (exp (f a)*exp _*fueled R.p R.K V).val=_
  rw [←NormedSpace.map_exp f hf,Real.exp_eq_exp_ℝ]
  rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_mul_assoc]
  rfl

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N" => CSide m B

theorem actualPaperNativeOriginalMaskedConstantNormalized432(R:GramM N)
    (s:Scree.Hub N→Pane N→ℝ)(a:ℝ)(P:Grasp Y B e)(A:Loom N)
    (f:Orbit N→Phys N→L[ℂ]ℂ)
    (hMask:∀ V:Orbit N,actualPaperNativeOriginalMaskedScalarSum432 R.p s V.1=a):
    actualPaperNativeOriginalLinearMarked432 (actualPaperNativeOriginalAddMaskedReg432 R s) P A f/
      partitionZ (actualPaperNativeOriginalAddMaskedReg432 R s) P A=
      actualPaperNativeOriginalLinearMarked432 R P A f/partitionZ R P A:=by
  refine actualPaperNativeOriginalBoardScalarNormalized432 (actualPaperNativeOriginalAddMaskedReg432 R s) R (a:ℂ) P A f rfl (fun _=>rfl) ?_
  intro V
  rw [actualPaperNativeOriginalAddMaskedBoard432,hMask V,←Complex.ofReal_exp]
  exact Complex.coe_smul _ _

end
end Paper
#print axioms Paper.actualPaperNativeOriginalAddMaskedExponent432
#print axioms Paper.actualPaperNativeOriginalAddMaskedBoard432
#print axioms Paper.actualPaperNativeOriginalMaskedConstantNormalized432
