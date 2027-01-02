import ActualPortTargetPackedCFCNative432
import ActualPortWilsonWeightLight432
import ActualPaperSmoothRadiusCutoffLight432
/-! Exact same actual doubled raw physical link integral, original
smooth Wilson scalar and arbitrary U-dependent exterior mark.
Native packed heat ratio equals the literal affine PRE CFC ratio;
the only factor is fixed nonzero 2^(dim/2), so totalized division
cancels. Separate physical p244 identifies C D0 and heat time, but
this law uses the actual affine kernel directly. No fitted limit,
partition positivity or old-source phase identification asserted. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1800000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortNativePackedAffineGaugeWeight432(β r:ℝ)(U:Bkg (More N)):ℂ:=
  (actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r)
    (actualPortNativeGaugeField432 U):ℂ)
def actualPortNativePackedAffineHeatIntegral432(β r:ℝ)(d:Site N)(s:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  ∫U:Bkg (More N),actualPortNativePackedAffineGaugeWeight432 β r U *
    actualPortHeatPackedReader432 (actualPortTargetLowerCut432 N)
      (spin N (Fin 3) spinJ) (actualPortTargetPhysicalCutSupportOrdered432 N) (O U)
      (acts (quant (cfc (fun x:ℝ=>Real.exp (s*x))
        (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U))))
        (pairWave (spin N (Fin 3) spinJ))) ∂YM.Wilson.prior SU.group (More N)
def actualPortNativeAffinePREHeatIntegral432(β r:ℝ)(d:Site N)(s:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  let J:=spin N (Fin 3) spinJ
  let B:=@cutM (Tx N (Fin 3)) (fun a b=>LinearOrder.toDecidableEq a b)
    (@compl (Finset (Tx N (Fin 3)))
      (@BooleanAlgebra.toCompl (Finset (Tx N (Fin 3)))
        (@Finset.booleanAlgebra (Tx N (Fin 3)) (inferInstance:Fintype (Tx N (Fin 3)))
          (fun a b=>LinearOrder.toDecidableEq a b)))
      (actualPortTargetLowerCut432 N))
  let C:=J*(B-(1-B))
  ∫U:Bkg (More N),
    let H:=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)
    actualPortNativePackedAffineGaugeWeight432 β r U *
      (Real.exp ((trace (cfc (fun x:ℝ=>Real.log (Real.cosh (s*x))) H)).re/2):ℂ) *
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C (C*(1-B)+J*((1/2:ℝ) •
          ((1:Op (Tx N (Fin 3)))+cfc (fun x:ℝ=>Real.tanh (s*x)) H))))*
        actualPortAuxFirstAlg432 (O U))
    ∂YM.Wilson.prior SU.group (More N)
theorem actualPortNativePackedAffineHeatIntegral432_eq(β r:ℝ)(d:Site N)(s:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortNativePackedAffineHeatIntegral432 β r d s O=
      (2:ℂ)^(Fintype.card (Tx N (Fin 3))/2)*actualPortNativeAffinePREHeatIntegral432 β r d s O:=by
  unfold actualPortNativePackedAffineHeatIntegral432 actualPortNativeAffinePREHeatIntegral432
  try dsimp only
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with U
  have h:=actualPortTargetPackedCFCNative432 U d s (O U)
  calc
    _=_:=congrArg (fun x:ℂ=>actualPortNativePackedAffineGaugeWeight432 β r U*x) h
    _=_:=by push_cast;ring
theorem actualPortTargetNativePackedAffineHeatRatio432(β r:ℝ)(d:Site N)(s:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortNativePackedAffineHeatIntegral432 β r d s O/
      actualPortNativePackedAffineHeatIntegral432 β r d s (fun _=>1)=
    actualPortNativeAffinePREHeatIntegral432 β r d s O/
      actualPortNativeAffinePREHeatIntegral432 β r d s (fun _=>1):=by
  rw [actualPortNativePackedAffineHeatIntegral432_eq,actualPortNativePackedAffineHeatIntegral432_eq,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num:(2:ℂ)≠0))]
end
end Paper
#print axioms Paper.actualPortNativePackedAffineHeatIntegral432_eq
#print axioms Paper.actualPortTargetNativePackedAffineHeatRatio432
