import ActualPortTargetPackedCFCNative432
import ActualPortTargetPackedNamedReadScalarAll432
/-! Literal same physical finite paired heat with an arbitrary common
raw scalar weight. This retains the actual primal/cue cabin factor
when used on the original terminal donor (rather than silently
substituting the simple Wilson scalar). -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortPackedArbitraryIntegral432(d:Site N)(s:ℝ)(F:Bkg (More N)→ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  ∫U:Bkg (More N),F U *
    actualPortHeatPackedReader432 (actualPortTargetLowerCut432 N)
      (spin N (Fin 3) spinJ) (actualPortTargetPhysicalCutSupportOrdered432 N) (O U)
      (acts (quant (cfc (fun x:ℝ=>Real.exp (s*x))
        (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U))))
        (pairWave (spin N (Fin 3) spinJ))) ∂YM.Wilson.prior SU.group (More N)
def actualPortPackedArbitraryAffinePREIntegral432(d:Site N)(s:ℝ)(F:Bkg (More N)→ℂ)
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
    F U *
      (Real.exp ((trace (cfc (fun x:ℝ=>Real.log (Real.cosh (s*x))) H)).re/2):ℂ) *
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C (C*(1-B)+J*((1/2:ℝ) •
          ((1:Op (Tx N (Fin 3)))+cfc (fun x:ℝ=>Real.tanh (s*x)) H))))*
        actualPortAuxFirstAlg432 (O U))
    ∂YM.Wilson.prior SU.group (More N)
theorem actualPortPackedArbitraryAffineIntegralEq432(d:Site N)(s:ℝ)(F:Bkg (More N)→ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortPackedArbitraryIntegral432 d s F O=
      (2:ℂ)^(Fintype.card (Tx N (Fin 3))/2)*actualPortPackedArbitraryAffinePREIntegral432 d s F O:=by
  unfold actualPortPackedArbitraryIntegral432 actualPortPackedArbitraryAffinePREIntegral432
  try dsimp only
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with U
  have h:=actualPortTargetPackedCFCNative432 U d s (O U)
  calc
    _=_:=congrArg (fun x:ℂ=>F U*x) h
    _=_:=by push_cast;ring
theorem actualPortPackedArbitraryAffineRatio432(d:Site N)(s:ℝ)(F:Bkg (More N)→ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortPackedArbitraryIntegral432 d s F O/
      actualPortPackedArbitraryIntegral432 d s F (fun _=>1)=
    actualPortPackedArbitraryAffinePREIntegral432 d s F O/
      actualPortPackedArbitraryAffinePREIntegral432 d s F (fun _=>1):=by
  rw [actualPortPackedArbitraryAffineIntegralEq432,actualPortPackedArbitraryAffineIntegralEq432,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num:(2:ℂ)≠0))]
def actualPortPackedArbitraryPREIntegral432(d:Site N)(u:ℝ)(F:Bkg (More N)→ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  ∫U:Bkg (More N),
    let V:=actualPortNativeGaugeField432 U
    F U*(actualPortTargetAuxHeatWeight432 d u V:ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C (C*actualPortTargetAuxHeatOperator432 d u 0 V))*actualPortAuxFirstAlg432 (O U))
    ∂YM.Wilson.prior SU.group (More N)
theorem actualPortPackedArbitraryNamedIntegralEq432(d:Site N)(u:ℝ)(F:Bkg (More N)→ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortPackedArbitraryAffinePREIntegral432 d (u/2) F O=
      actualPortPackedArbitraryPREIntegral432 d u F O:=by
  unfold actualPortPackedArbitraryAffinePREIntegral432 actualPortPackedArbitraryPREIntegral432
  dsimp only
  apply integral_congr_ae
  filter_upwards [] with U
  have h:=actualPortTargetPackedNamedReadScalarAll432 U d u (O U)
  simpa only [mul_assoc] using
    congrArg (fun x:ℂ=>F U*x) h

theorem actualPortPackedArbitraryRatio432(d:Site N)(u:ℝ)(F:Bkg (More N)→ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortPackedArbitraryIntegral432 d (u/2) F O/
      actualPortPackedArbitraryIntegral432 d (u/2) F (fun _=>1)=
    actualPortPackedArbitraryPREIntegral432 d u F O/
      actualPortPackedArbitraryPREIntegral432 d u F (fun _=>1):=by
  rw [←actualPortPackedArbitraryNamedIntegralEq432,←actualPortPackedArbitraryNamedIntegralEq432]
  exact actualPortPackedArbitraryAffineRatio432 d (u/2) F O
end
end Paper
#print axioms Paper.actualPortPackedArbitraryAffineIntegralEq432
#print axioms Paper.actualPortPackedArbitraryAffineRatio432
#print axioms Paper.actualPortPackedArbitraryNamedIntegralEq432
#print axioms Paper.actualPortPackedArbitraryRatio432
