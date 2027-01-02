import ActualOldNativeCoarseBandCommonEnvelopes432
import ActualOldNativeBandErrorFrechetEntryPrice432
import ActualOldNativeBandTransportFrechetEntryPrice432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 200000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeBandErrorCommonValueJet432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite n)(η K:ℝ)(hη:0<η)(hK:0<K)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (i j:Spin)(p:ActualOldNativeTwoBandPaths432×Fin 4)(c d:Fin 3):
    let P0:=actualOldNativeBandErrorCommonEnvelope432 F cut η K η K hη hK rm stride a
    let P12:=actualOldNativeBandErrorCommonEnvelope432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a
    let f:=fun v:E=>(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).coeff i j p c d
    ContDiff ℝ 2 f ∧ ∀v:E,‖v‖≤R→‖v‖<K*η/36→
      ‖f v‖≤P0.value i j p c d ∧ ‖fderiv ℝ f v‖≤P12.value i j p c d ∧
        ‖fderiv ℝ (fderiv ℝ f) v‖≤P12.value i j p c d:=by
  let P0:=actualOldNativeBandErrorCommonEnvelope432 F cut η K η K hη hK rm stride a
  let P12:=actualOldNativeBandErrorCommonEnvelope432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a
  let f:=fun v:E=>(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).coeff i j p c d
  let w:ℝ:=(actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a).weight i j p
  have hw:0<w:=by dsimp [w,actualOldNativeBandError432];positivity
  refine ⟨actualOldNativeDirectBandErrorCoeffSmooth432 F cut η K rm stride a i j p c d,?_⟩
  intro v hv hcap
  have h0:=actualOldNativeBandErrorEntryEnvelope432 F (Uexp v) cut η K rm stride a hη hK i j p c d
  have h1:=actualOldNativeBandErrorFrechetEntryPrice432 F R B C hB hC hFrame v hv cut η K hη hK hcap rm stride a false i j p c d
  have h2:=actualOldNativeBandErrorFrechetEntryPrice432 F R B C hB hC hFrame v hv cut η K hη hK hcap rm stride a true i j p c d
  have hP0:=actualOldNativeBandErrorCommonEnvelopeWeighted432 F cut η K η K hη hK rm stride a i j p c d
  have hP12:=actualOldNativeBandErrorCommonEnvelopeWeighted432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a i j p c d
  change w*‖f v‖≤_ at h0
  change w*P0.value i j p c d=_ at hP0
  change w*P12.value i j p c d=_ at hP12
  change w*‖((‖fderiv ℝ f v‖:ℝ):ℂ)‖≤_ at h1
  change w*‖((‖fderiv ℝ (fderiv ℝ f) v‖:ℝ):ℂ)‖≤_ at h2
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (fderiv ℝ f v))] at h1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ f) v))] at h2
  exact ⟨le_of_mul_le_mul_left (h0.trans_eq hP0.symm) hw,
    le_of_mul_le_mul_left (h1.trans_eq hP12.symm) hw,
    le_of_mul_le_mul_left (h2.trans_eq hP12.symm) hw⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorCommonValueJet432
