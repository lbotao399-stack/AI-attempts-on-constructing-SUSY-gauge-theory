import ActualPortTargetProperShapeWholeIntegral432
import ActualPortTargetMirrorInvolution432
import ActualPortTargetMirrorGeometry432
/-! Literal actual target auxiliary whole integral: a common scalar
past-half multiplier in the marked fields is exactly a reflected
pair of scalar weights in the same raw measure and same heat kernel.
This does not assert the original cabin supplies such a multiplier,
nor a positive normalizer ratio. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 800000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
local notation "G" => actualPortGrass432 (Tx N (Fin 3))
local notation "U" => TargetNativeGaugeField (N*2)
def actualPortAuxHalfWeighted432(β r u m:ℝ)(d:Site N)(s:U→ℂ)(F:U→G):ℂ:=
  ∫V:U,(actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) V*
    actualPortTargetAuxHeatWeight432 d u V:ℝ) •
      ((star (s (actualPortTargetMirrorLinks432 3 V))*s V)*
      actualPortBerezinLight432 (actualPortGrassGaussian432
      (spin N (Fin 3) actualPortTargetChargeLight432*actualPortTargetAuxHeatOperator432 d u m V)*F V))
      ∂actualPortTargetGaugeMeasureLight432 (N*2)
theorem actualPortAuxHalfScalarReweight432(β r u m:ℝ)(d:Site N)
    (s:U→ℂ)(F H:U→G){θ:G→G}(h:actualPortTargetIsMirror432 θ):
    actualPortTargetAuxWholeIntegral432 β r u m d
      (fun V=>θ (s (actualPortTargetMirrorLinks432 3 V) • F (actualPortTargetMirrorLinks432 3 V))*(s V • H V))=
      actualPortAuxHalfWeighted432 β r u m d s
      (fun V=>θ (F (actualPortTargetMirrorLinks432 3 V))*H V):=by
  unfold actualPortTargetAuxWholeIntegral432 actualPortAuxHalfWeighted432
  apply integral_congr_ae
  filter_upwards [] with V
  rw [h.smul,smul_mul_smul_comm,Algebra.mul_smul_comm,map_smul,smul_eq_mul]
theorem actualPortAuxHalfScalarRealScale432(β r u m:ℝ)(d:Site N)
    (a:ℝ)(s:U→ℂ)(F H:U→G){θ:G→G}(h:actualPortTargetIsMirror432 θ):
    actualPortTargetAuxWholeIntegral432 β r u m d
      (fun V=>θ (((a:ℂ)*s (actualPortTargetMirrorLinks432 3 V)) • F (actualPortTargetMirrorLinks432 3 V))*
        (((a:ℂ)*s V) • H V))=
      (a*a:ℝ) • actualPortAuxHalfWeighted432 β r u m d s
      (fun V=>θ (F (actualPortTargetMirrorLinks432 3 V))*H V):=by
  have hh:=actualPortAuxHalfScalarReweight432 β r u m d (fun V=>(a:ℂ)*s V) F H h
  rw [hh]
  unfold actualPortAuxHalfWeighted432
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards [] with V
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.real_smul]
  push_cast
  ring
theorem actualPortAuxHalfScalarNormalized432(β r u m:ℝ)(d:Site N)
    (a:ℝ)(s:U→ℂ)(F H:U→G){θ:G→G}(h:actualPortTargetIsMirror432 θ)
    (Zd:ℂ)(ha:a≠0)
    (hZ:(a*a:ℝ) • Zd=actualPortTargetAuxWholeIntegral432 β r u m d (fun _=>1)):
    actualPortTargetAuxWholeIntegral432 β r u m d
      (fun V=>θ (((a:ℂ)*s (actualPortTargetMirrorLinks432 3 V)) • F (actualPortTargetMirrorLinks432 3 V))*
        (((a:ℂ)*s V) • H V))/
      actualPortTargetAuxWholeIntegral432 β r u m d (fun _=>1)=
      actualPortAuxHalfWeighted432 β r u m d s
        (fun V=>θ (F (actualPortTargetMirrorLinks432 3 V))*H V)/Zd:=by
  rw [actualPortAuxHalfScalarRealScale432 _ _ _ _ _ _ _ _ _ h,←hZ]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast ha))
end
end Paper
#print axioms Paper.actualPortAuxHalfScalarReweight432
#print axioms Paper.actualPortAuxHalfScalarRealScale432

#print axioms Paper.actualPortAuxHalfScalarNormalized432
