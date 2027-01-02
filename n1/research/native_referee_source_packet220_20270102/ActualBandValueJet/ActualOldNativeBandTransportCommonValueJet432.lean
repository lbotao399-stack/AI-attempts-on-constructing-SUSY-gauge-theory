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
theorem actualOldNativeBandTransportCommonValueJet432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
    (i j:Spin)(p:ActualOldNativeBandPath432)(c d:Fin 3):
    let P0:=actualOldNativeBandTransportCommonEnvelope432 F cut 1 (by norm_num) rm stride a
    let P12:=actualOldNativeBandTransportCommonEnvelope432 F cut (8*(B+C+B^2)) (by positivity) rm stride a
    let f:=fun v:E=>(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).coeff i j p c d
    ContDiff ℝ 2 f ∧ ∀v:E,‖v‖≤R→
      ‖f v‖≤P0.value i j p c d ∧ ‖fderiv ℝ f v‖≤P12.value i j p c d ∧
        ‖fderiv ℝ (fderiv ℝ f) v‖≤P12.value i j p c d:=by
  let P0:=actualOldNativeBandTransportCommonEnvelope432 F cut 1 (by norm_num) rm stride a
  let P12:=actualOldNativeBandTransportCommonEnvelope432 F cut (8*(B+C+B^2)) (by positivity) rm stride a
  let f:=fun v:E=>(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).coeff i j p c d
  let w:ℝ:=(actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a).weight i j p
  have hw:0<w:=by dsimp [w,actualOldNativeBandTransport432];positivity
  refine ⟨actualOldNativeDirectBandTransportCoeffSmooth432 F cut rm stride a i j p c d,?_⟩
  intro v hv
  have h0:=actualOldNativeBandTransportEndpointEnvelope432 F (Uexp v) cut rm stride a ha i j p c d
  have h1:=actualOldNativeBandTransportFrechetEntryPrice432 F R B C hB hC hFrame v hv cut rm stride a ha false i j p c d
  have h2:=actualOldNativeBandTransportFrechetEntryPrice432 F R B C hB hC hFrame v hv cut rm stride a ha true i j p c d
  have hP0:=actualOldNativeBandTransportCommonEnvelopeWeighted432 F cut 1 (by norm_num) rm stride a i j p c d
  have hP12:=actualOldNativeBandTransportCommonEnvelopeWeighted432 F cut (8*(B+C+B^2)) (by positivity) rm stride a i j p c d
  change w*‖f v‖≤_ at h0
  change w*P0.value i j p c d=_ at hP0
  change w*P12.value i j p c d=_ at hP12
  change w*‖((‖fderiv ℝ f v‖:ℝ):ℂ)‖≤_ at h1
  change w*‖((‖fderiv ℝ (fderiv ℝ f) v‖:ℝ):ℂ)‖≤_ at h2
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (fderiv ℝ f v))] at h1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ f) v))] at h2
  exact ⟨le_of_mul_le_mul_left (h0.trans_eq (by simpa only [one_mul] using hP0.symm)) hw,
    le_of_mul_le_mul_left (h1.trans_eq hP12.symm) hw,
    le_of_mul_le_mul_left (h2.trans_eq hP12.symm) hw⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportCommonValueJet432
