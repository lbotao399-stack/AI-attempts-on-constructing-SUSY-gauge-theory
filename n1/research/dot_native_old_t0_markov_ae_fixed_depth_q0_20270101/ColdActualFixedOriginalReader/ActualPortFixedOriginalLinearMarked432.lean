import ActualPortFixedEvalOriginalPrefixFineRebind432
import ActualPaperNativeOriginalFixedNormalizedError432
/-! Exact original Fixed.Test evaluation is the same actual linear
marked reader on its original GramM/DenZ/city. This connects literal
whole physical operator tests to original compensated marked relay and
ratio error (the fitted quantitative bound remains a separate input).
-/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 700000

def actualPortFixedOriginalLinearReader432 (N:Side)(F:YM.CF.Fixed.Test N)(V:Orbit N):Phys N→L[ℂ]ℂ where
  toFun x:=inner ℂ (mateK N) (acts (F V.1) x)
  map_add' x y:=by rw [map_add,inner_add_right]
  map_smul' c x:=by rw [map_smul,inner_smul_right];rfl

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N" => CSide m B

theorem actualPortFixedOriginalNumeratorLinear432(P:Grasp Y B e)(R:GramM N)(A:Loom N)
    (F:YM.CF.Fixed.Test N):
    YM.CF.Fixed.numerator P R A F=
      actualPaperNativeOriginalLinearMarked432 R P A (actualPortFixedOriginalLinearReader432 N F):=rfl

theorem actualPortFixedOriginalNormalizedLinear432(P:Grasp Y B e)(R:GramM N)(A:Loom N)
    (F:YM.CF.Fixed.Test N):
    YM.CF.Fixed.evalNormalized P R A F=
      actualPaperNativeOriginalLinearMarked432 R P A (actualPortFixedOriginalLinearReader432 N F)/partitionZ R P A:=rfl

theorem actualPortFixedOriginalCompensatedNormalizedError432(P:Grasp Y B e)(R S:GramM N)(A A':Loom N)
    (F G:YM.CF.Fixed.Test N)(d δ M:ℝ)(hd:0<d)(hδ:0≤δ)(hM:0≤M)
    (hD:d≤‖partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A‖)
    (hE:‖partitionZ (actualPaperNativeOriginalScalarReset432 R (-R.v)) P A-
      partitionZ (actualPaperNativeOriginalScalarReset432 S (-S.v)) P A'‖≤δ)
    (hP:‖YM.CF.Fixed.numerator P (actualPaperNativeOriginalScalarReset432 R (-R.v)) A F-
      YM.CF.Fixed.numerator P (actualPaperNativeOriginalScalarReset432 S (-S.v)) A' G‖≤δ)
    (hQ:‖YM.CF.Fixed.numerator P (actualPaperNativeOriginalScalarReset432 S (-S.v)) A' G‖≤M)
    (he:δ≤d/2):
    ‖YM.CF.Fixed.evalNormalized P R A F-YM.CF.Fixed.evalNormalized P S A' G‖≤(1/d+2*M/d^2)*δ:=by
  rw [actualPortFixedOriginalNormalizedLinear432,actualPortFixedOriginalNormalizedLinear432]
  exact actualPaperNativeOriginalCompensatedNormalizedError432 R S P A A'
    (actualPortFixedOriginalLinearReader432 N F) (actualPortFixedOriginalLinearReader432 N G)
    d δ M hd hδ hM hD hE hP hQ he
end
end Paper
#print axioms Paper.actualPortFixedOriginalNumeratorLinear432
#print axioms Paper.actualPortFixedOriginalNormalizedLinear432
#print axioms Paper.actualPortFixedOriginalCompensatedNormalizedError432
