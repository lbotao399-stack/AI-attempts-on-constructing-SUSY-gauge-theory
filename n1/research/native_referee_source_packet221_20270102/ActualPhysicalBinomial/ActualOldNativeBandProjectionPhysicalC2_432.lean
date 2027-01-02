import ActualOldNativeBandCommonJetAdapter432
import ActualOldNativePhysicalBandFieldCommonJetBound432
import ActualNativeHalfProjectionBudget432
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

/-- Literal actual physical H projection, including the complete
identity and original transport × full binomial path series. -/
theorem actualOldNativeBandProjectionPhysicalC2_432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hR:0<R)(hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite n)(η K:ℝ)(hη:0<η)(hK:0<K)(hRcap:R≤K*η/36)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
    (q0 q1 q2 b c:ℝ≥0∞)(hq0:q0≠⊤)(hq1:q1≠⊤)(hq2:q2≠⊤)(hb:b≠⊤)(hc:c≠⊤)
    (hA0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a)
      (actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a).e0) q0)
    (hA1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a)
      (actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a).e1) q1)
    (hA2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a)
      (actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a).e2) q2)
    (hE0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a).e0) (1/4))
    (hE1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a).e1) b)
    (hE2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a).e2) c)
    (i j:Spin)(u w:Fin 3):
    ContDiffOn ℝ 2 (fun x:X=>(actualOldNativeBandProjection432 F (Uexp x) cut η K rm stride a).signed (i,u) (j,w)) (Metric.ball (0:X) R):=by
  let A:=actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a
  let E:=actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a
  let f:=actualOldNativeBandTransportPathField432 F cut rm stride a
  let g:=actualOldNativeBandErrorPathField432 F cut η K rm stride a
  let P:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a
  let Q:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a
  let s:=Metric.ball (0:X) R
  have hAW:∀i j p,1≤A.weight i j p:=by
    intro i j p
    dsimp [A,actualOldNativeBandTransport432]
    apply Real.one_le_exp
    positivity
  have hEW:∀i j p,1≤E.weight i j p:=by
    intro i j p
    dsimp [E,actualOldNativeBandError432]
    apply Real.one_le_exp
    positivity
  let hf:=actualOldNativeBandTransportFieldCommonJetBound432 F R B C hB hC hFrame cut rm stride a ha
  let hg:=actualOldNativeBandErrorFieldCommonJetBound432 F R B C hB hC hFrame cut η K hη hK hRcap rm stride a ha
  have ht:=actualNativeHalfProjectionC2_432 A E f g P Q s Metric.isOpen_ball (convex_ball (0:X) R).isPreconnected
    0 (Metric.mem_ball_self hR) hf hg hAW hEW q0 q1 q2 b c hq0 hq1 hq2 hb hc hA0 hA1 hA2 hE0 hE1 hE2 i j u w
  have heq:(fun x:X=>∑'p:(actualNativeHalfProjectionPath432 A E).Path i j,
      actualNativeHalfProjectionField432 A E f g i j p x u w)=
    (fun x:X=>(actualOldNativeBandProjection432 F (Uexp x) cut η K rm stride a).signed (i,u) (j,w)):=by
    funext x
    change (actualNativePathFieldAt432 (actualNativeHalfProjectionPath432 A E) (actualNativeHalfProjectionField432 A E f g) x).signed (i,u) (j,w)=_
    rw [actualNativeHalfProjectionFieldAt432]
    rfl
  exact heq ▸ ht
#print axioms actualOldNativeBandProjectionPhysicalC2_432
end
end Step17Source.Occupied.Marked
