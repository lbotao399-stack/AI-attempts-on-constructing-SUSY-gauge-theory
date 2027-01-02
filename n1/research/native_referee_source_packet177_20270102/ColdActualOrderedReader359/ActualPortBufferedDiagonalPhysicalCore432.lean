import ActualBufferedMarkSupport432
import ActualPortBufferedFinePhysicalExtract432
import ActualPortTargetGaugeMeasurableEquiv432
/-! Literal terminal both-mark on the same diagonal (U,U). Actual physical support and Tame from original AtSupport, no independent fitted data. Its use in a given terminal integral requires actual Roof solar identity on support, not assumed globally. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Pastry YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Skye YM.CF.Scree YM.CF.Buffered YM.CF.Buffered.Advance YM.RG YM.Push.SectorMeasure MeasureTheory Matrix Finset
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
local instance : MeasurableSpace TargetMatrixSU2:=borel _
local instance : BorelSpace TargetMatrixSU2:=⟨rfl⟩
variable {m B:Side}
local notation "N"=>CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortBufferedDiagonalPhysicalMark432(X:Sheen m B)(d:Site N)(f:Mark N)
    (U:TargetNativeGaugeField (N*2)):actualPortGrass432 (Tx N (Fin 3)):=
  actualPortBufferedPhysicalFineSigma432 X d
    (f ((actualPortGaugeMeasurableEquiv432 (N*2)).symm U,(actualPortGaugeMeasurableEquiv432 (N*2)).symm U))

theorem actualPortBufferedDiagonalPhysicalMarkRoster432(X:Sheen m B)(d:Site N)(f:Mark N)
    (U:TargetNativeGaugeField (N*2)):
    actualPortBufferedDiagonalPhysicalMark432 X d f U=
      ∑ t:Finset (Single N),
      star (crumb (twist (star (flake (Tset N)ᶜ)) (f ((actualPortGaugeMeasurableEquiv432 (N*2)).symm U,(actualPortGaugeMeasurableEquiv432 (N*2)).symm U))) t) •
      ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
        (actualPortOriginalToPhysicalSigma432 N ((t.sort (·≤·)).map
          (actualPortBufferedDriftSigma432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ))).prod):=by
  unfold actualPortBufferedDiagonalPhysicalMark432 actualPortBufferedPhysicalFineSigma432
    actualPortBufferedOriginalFineSigma432 actualPortBufferedSigmaExtract432
  simp only [actualPortOriginalToPhysicalSigmaSum432,map_sum,actualPortOriginalToPhysicalSigmaSmul432,map_smul]

theorem actualPortBufferedDiagonalPhysicalMarkPast432(X:Sheen m B)(d:Site N)(f:Mark N)
    {S:Support (More N)}{b:Bool}(hf:AtSupport b S f)
    (hS:∀i∈modesIn N S,(i.1.1 3).valMinAbs<0)(U:TargetNativeGaugeField (N*2)):
    actualPortBufferedDiagonalPhysicalMark432 X d f U∈actualPortTargetPastGrass432 N:=by
  unfold actualPortBufferedDiagonalPhysicalMark432
  exact actualPortBufferedPhysicalFineSigmaPast432 X d _
    (hf.allV _) hS

theorem actualPortBufferedDiagonalPhysicalMarkCoeffEnvelope432(X:Sheen m B)(d:Site N)
    (f:Mark N){S:Support (More N)}{b:Bool}(hf:AtSupport b S f)
    (t:Finset (Single N)):
    Envelope (fun U:TargetNativeGaugeField (N*2)=>
      star (crumb (twist (star (flake (Tset N)ᶜ)) (f ((actualPortGaugeMeasurableEquiv432 (N*2)).symm U,(actualPortGaugeMeasurableEquiv432 (N*2)).symm U))) t)):=by
  let F:=fun U:TargetNativeGaugeField (N*2)=>
    f ((actualPortGaugeMeasurableEquiv432 (N*2)).symm U,(actualPortGaugeMeasurableEquiv432 (N*2)).symm U)
  have hV:Measurable (actualPortGaugeMeasurableEquiv432 (N*2)).symm:=(actualPortGaugeMeasurableEquiv432 (N*2)).symm.measurable
  have hF:Envelope F:=Env.along hf.env (hV.prodMk hV)
  let R:FC (Single N)→ℂ:=fun A=>star (crumb (twist (star (flake (Tset N)ᶜ)) A) t)
  have hT:Continuous (fun A:FC (Single N)=>twist (star (flake (Tset N)ᶜ)) A):=
    (twist (star (flake (Tset N)ᶜ))).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hR:Continuous R:=by
    unfold R crumb
    exact (hT.matrix_elem t (∅:Finset (Single N))).star
  exact actualPaperNativeEnvelopeComp432 F hF R hR

theorem actualPortBufferedDiagonalPhysicalMarkTame432(X:Sheen m B)(d:Site N)(f:Mark N){S:Support (More N)}{b:Bool}(hf:AtSupport b S f)
    (r:actualPortGrass432 (Tx N (Fin 3))→ₗ[ℂ]ℂ):
    Measurable (fun U=>r (actualPortBufferedDiagonalPhysicalMark432 X d f U)) ∧
      ∃C:ℝ,∀U,‖r (actualPortBufferedDiagonalPhysicalMark432 X d f U)‖≤C:=by
  let C:=fun (U:TargetNativeGaugeField (N*2)) (t:Finset (Single N))=>
    star (crumb (twist (star (flake (Tset N)ᶜ))
      (f ((actualPortGaugeMeasurableEquiv432 (N*2)).symm U,(actualPortGaugeMeasurableEquiv432 (N*2)).symm U))) t)
  let G:=fun t:Finset (Single N)=>
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalToPhysicalSigma432 N (((t.sort (·≤·)).map
        (actualPortBufferedDriftSigma432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ))).prod))
  simp_rw [actualPortBufferedDiagonalPhysicalMarkRoster432,map_sum,map_smul,smul_eq_mul]
  change Measurable (fun U=>∑t,C U t*r (G t))∧∃K:ℝ,∀U,‖∑t,C U t*r (G t)‖≤K
  have hE:Envelope (fun U:TargetNativeGaugeField (N*2)=>∑t:Finset (Single N),C U t*r (G t)):=by
    apply actualPaperNativeEnvelopeSum432
    intro t ht
    exact env_mult (actualPortBufferedDiagonalPhysicalMarkCoeffEnvelope432 X d f hf t)
      ⟨measurable_const,‖r (G t)‖,fun _=>le_rfl⟩
  exact ⟨hE.meas,hE.cost⟩
end
end Paper
#print axioms Paper.actualPortBufferedDiagonalPhysicalMarkRoster432
#print axioms Paper.actualPortBufferedDiagonalPhysicalMarkPast432
#print axioms Paper.actualPortBufferedDiagonalPhysicalMarkCoeffEnvelope432
#print axioms Paper.actualPortBufferedDiagonalPhysicalMarkTame432
