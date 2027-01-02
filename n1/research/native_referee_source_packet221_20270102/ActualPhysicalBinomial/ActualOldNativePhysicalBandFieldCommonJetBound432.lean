import ActualOldNativeBandCommonJetAdapter432
import ActualOldNativeBandErrorBinomialPhysicalC2_432
import ActualNativeCommonFieldJetClosure432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal Matrix.Norms.L2Operator Topology
open Set
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "X" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:X) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))

/-- Actual transport field on the same original grouped Fourier label family. -/
def actualOldNativeBandTransportPathField432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualNativePathField432 (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a) X :=
  fun i j p v=>(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).coeff i j p

theorem actualOldNativeBandErrorFieldCommonJetBound432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite n)(η K:ℝ)(hη:0<η)(hK:0<K)(hRcap:R≤K*η/36)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    ActualNativeCommonFieldJetBound432 (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorPathField432 F cut η K rm stride a)
      (actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a) (Metric.ball (0:X) R):=by
  let P:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a
  constructor
  · exact actualOldNativeBandErrorPathFieldC2_432 F cut η K rm stride a
  · intro i j p u w x hx
    have hn:‖x‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx
    have h:=actualOldNativeBandErrorPathLineValueJet432 F R B C hB hC hFrame cut η K hη hK rm stride a
      x 0 hn.le (by simp) (hn.trans_le hRcap) i j p u w
    have hv:=h.1
    change ‖(actualOldNativeBandError432 F (Uexp (x+(0:ℝ) • (0:X))) cut η K rm stride a).coeff i j p u w‖≤P.e0 i j p u w at hv
    rw [zero_smul,add_zero] at hv
    exact hv
  · intro i j p u w x hx v hv
    have hn:‖x‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx
    exact (actualOldNativeBandErrorPathLineValueJet432 F R B C hB hC hFrame cut η K hη hK rm stride a
      x v hn.le hv (hn.trans_le hRcap) i j p u w).2.1
  · intro i j p u w x hx v hv
    have hn:‖x‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx
    exact (actualOldNativeBandErrorPathLineValueJet432 F R B C hB hC hFrame cut η K hη hK rm stride a
      x v hn.le hv (hn.trans_le hRcap) i j p u w).2.2
#print axioms actualOldNativeBandErrorFieldCommonJetBound432

theorem actualOldNativeBandTransportFieldCommonJetBound432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite n)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    ActualNativeCommonFieldJetBound432 (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a)
      (actualOldNativeBandTransportPathField432 F cut rm stride a)
      (actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a) (Metric.ball (0:X) R):=by
  let P:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a
  constructor
  · intro i j p c d
    exact actualOldNativeDirectBandTransportCoeffSmooth432 F cut rm stride a i j p c d
  · intro i j p u w x hx
    have hn:‖x‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx
    have h:=actualOldNativeBandTransportPathLineValueJet432 F R B C hB hC hFrame cut rm stride a ha
      x 0 hn.le (by simp) i j p u w
    have hv:=h.1
    change ‖(actualOldNativeBandTransport432 F (Uexp (x+(0:ℝ) • (0:X))) cut rm stride a).coeff i j p u w‖≤P.e0 i j p u w at hv
    rw [zero_smul,add_zero] at hv
    exact hv
  · intro i j p u w x hx v hv
    have hn:‖x‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx
    exact (actualOldNativeBandTransportPathLineValueJet432 F R B C hB hC hFrame cut rm stride a ha
      x v hn.le hv i j p u w).2.1
  · intro i j p u w x hx v hv
    have hn:‖x‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx
    exact (actualOldNativeBandTransportPathLineValueJet432 F R B C hB hC hFrame cut rm stride a ha
      x v hn.le hv i j p u w).2.2
#print axioms actualOldNativeBandTransportFieldCommonJetBound432

end
end Step17Source.Occupied.Marked
