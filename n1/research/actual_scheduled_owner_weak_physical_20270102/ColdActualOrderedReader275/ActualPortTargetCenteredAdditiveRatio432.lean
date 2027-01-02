import ActualPortTargetCenteredAdditiveOrdinary432
import ActualPortTargetNativePackedAffineHeatRatio432
/-! Same actual doubled raw Haar/smooth Wilson and heat weight, same
U-dependent separated physical roster. Centered PRE inverse source
and additive ordinary normalized heat law agree with one common fixed
(nonzero) auxiliary and scale factor. Totalized division only; no
interacting partition nonzero or fitted comparison. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
def actualPortTargetCenteredPreHeatIntegral432(β rCut:ℝ)(d:Site N)(u mu:ℝ)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432)):ℂ:=
  let r:ℂ:=(mu/(1+mu):ℝ)
  let a:ℂ:=(Real.sqrt (1+mu):ℝ)
  let b:ℂ:=a⁻¹
  let C:=actualPortAuxPhysicalCharge432 N
  ∫U:Bkg (More N),
    let V:=actualPortNativeGaugeField432 U
    (actualPortNativePackedAffineGaugeWeight432 β rCut U*(actualPortTargetAuxHeatWeight432 d u V:ℂ))*
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C ((1-r) • (C*actualPortTargetAuxHeatOperator432 d u 0 V)+r • C))*
          actualPortAuxFirstAlg432 (((actualPortGeneralScaledRoster432 b (w U)).map
            fun e=>actualPortGeneralConstPre432 e.1 e.2).prod))
    ∂YM.Wilson.prior SU.group (More N)
def actualPortTargetAdditiveOrdinaryHeatIntegral432(β rCut:ℝ)(d:Site N)(u mu:ℝ)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432)):ℂ:=
  let C:=actualPortAuxPhysicalCharge432 N
  ∫U:Bkg (More N),
    let V:=actualPortNativeGaugeField432 U
    (actualPortNativePackedAffineGaugeWeight432 β rCut U*(actualPortTargetAuxHeatWeight432 d u V:ℂ))*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*actualPortTargetAuxHeatOperator432 d u mu V)*
          (((w U).map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod))
    ∂YM.Wilson.prior SU.group (More N)

theorem actualPortTargetCenteredAdditiveRatio432(β rCut:ℝ)(d:Site N)(u mu:ℝ)(hmu: -1<mu)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432))(hw:∀U,( (w U).map Prod.fst).Nodup):
    actualPortTargetCenteredPreHeatIntegral432 β rCut d u mu w/
      actualPortTargetCenteredPreHeatIntegral432 β rCut d u mu (fun _=>[])=
    actualPortTargetAdditiveOrdinaryHeatIntegral432 β rCut d u mu w/
      actualPortTargetAdditiveOrdinaryHeatIntegral432 β rCut d u mu (fun _=>[]):=by
  obtain ⟨ρ,hρ,h⟩:=actualPortTargetCenteredAdditiveOrdinary432 (N:=N)
  let a:ℂ:=(Real.sqrt (1+mu):ℝ)
  let K:=ρ*(a^Fintype.card (AuxTx432 N))⁻¹
  have ha:a≠0:=by unfold a;exact_mod_cast (Real.sqrt_pos.2 (by linarith:0<1+mu)).ne'
  have hK:K≠0:=mul_ne_zero hρ (inv_ne_zero (pow_ne_zero _ ha))
  have he:∀w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432),
      (∀U,((w U).map Prod.fst).Nodup)→
      actualPortTargetCenteredPreHeatIntegral432 β rCut d u mu w=
        K*actualPortTargetAdditiveOrdinaryHeatIntegral432 β rCut d u mu w:=by
    intro w hw
    unfold actualPortTargetCenteredPreHeatIntegral432 actualPortTargetAdditiveOrdinaryHeatIntegral432
    dsimp only
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with U
    have hh:=h U d u mu hmu (w U) (hw U)
    dsimp only at hh
    rw [hh]
    unfold K a
    ring
  rw [he w hw,he (fun _=>[]) (by simp),mul_div_mul_left _ _ hK]
end
end Paper
#print axioms Paper.actualPortTargetCenteredAdditiveRatio432
