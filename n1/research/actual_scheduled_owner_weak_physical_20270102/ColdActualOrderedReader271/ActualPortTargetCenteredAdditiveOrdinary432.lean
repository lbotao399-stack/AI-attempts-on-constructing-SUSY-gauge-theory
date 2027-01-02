import ActualPortAuxCenteredAdditiveOrdinary432
import ActualPortTargetHeatAdditiveLiteral432
/-! Literal same physical doubled H and selected heat time. Centered
PRE with the inverse-scaled local roster equals the actual additive
ordinary marked target with one fixed nonzero auxiliary orientation
and common scalar power. No independent fitted source or cut. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
theorem actualPortTargetCenteredAdditiveOrdinary432:
  ∃ρ:ℂ,ρ≠0 ∧ ∀(U:Bkg (More N))(d:Site N)(u mu:ℝ)(hmu: -1<mu)
      (w:List (Site N×ActualPortLocalConstCoeff432)),(w.map Prod.fst).Nodup→
    let V:=actualPortNativeGaugeField432 U
    let C:=actualPortAuxPhysicalCharge432 N
    let r:ℂ:=(mu/(1+mu):ℝ)
    let a:ℂ:=(Real.sqrt (1+mu):ℝ)
    let b:ℂ:=a⁻¹
    actualPortBerezinLight432 (actualPortGrassGaussian432
      (actualPortAuxPreKernel432 C ((1-r) • (C*actualPortTargetAuxHeatOperator432 d u 0 V)+r • C))*
          actualPortAuxFirstAlg432 (((actualPortGeneralScaledRoster432 b w).map
            fun e=>actualPortGeneralConstPre432 e.1 e.2).prod))=
      (ρ*(a^Fintype.card (AuxTx432 N))⁻¹)*actualPortBerezinLight432
        (actualPortGrassGaussian432 (C*actualPortTargetAuxHeatOperator432 d u mu V)*
          ((w.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod)):=by
  obtain ⟨ρ,hρ,h⟩:=actualPortAuxCenteredAdditiveOrdinary432 (N:=N)
  refine ⟨ρ,hρ,?_⟩
  intro U d u mu hmu w hw V C r a b
  obtain ⟨ha,hb,hqa,hqb,hab⟩:=actualPortCenteredAdditiveRoot432 mu hmu
  have hac:a≠0:=by unfold a;exact_mod_cast ha.ne'
  have hq:a*a*(1-r)=1:=by unfold a r;exact_mod_cast hqa
  have hbc:a*b=1:=by unfold b;exact mul_inv_cancel₀ hac
  have hP:((1+mu:ℝ):ℂ)≠0:=by exact_mod_cast (show 1+mu≠0 by linarith)
  have hsR:(1-mu/(1+mu))*(1+mu)=1:=by
    field_simp [show (1+mu:ℝ)≠0 by linarith]
    ring
  have hs:(1-r)*((1+mu:ℝ):ℂ)=1:=by
    unfold r
    exact_mod_cast hsR
  have hK:=actualPortTargetHeatAdditiveLiteral432 d u mu hmu V C
  change ((1+mu:ℝ):ℂ) • ((1-r) • (C*actualPortTargetAuxHeatOperator432 d u 0 V)+r • C)=
      C*actualPortTargetAuxHeatOperator432 d u mu V at hK
  have he:(1-r) • (C*actualPortTargetAuxHeatOperator432 d u mu V)=
      (1-r) • (C*actualPortTargetAuxHeatOperator432 d u 0 V)+r • C:=by rw [←hK,smul_smul,hs,one_smul]
  rw [←he]
  exact h (C*actualPortTargetAuxHeatOperator432 d u mu V) (1-r) a b hac hq hbc w hw
end
end Paper
#print axioms Paper.actualPortTargetCenteredAdditiveOrdinary432
