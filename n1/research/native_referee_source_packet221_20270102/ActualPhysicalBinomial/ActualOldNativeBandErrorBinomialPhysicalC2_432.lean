import ActualOldNativeBandCommonJetAdapter432
import ActualNativeQuarterBinomialFieldC2_432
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

/-- Literal physical coarse error field, on the fixed actual flat path
label family; changing v changes only the genuine coefficients. -/
def actualOldNativeBandErrorPathField432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualNativePathField432 (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a) X :=
  fun i j p v=>(actualOldNativeBandError432 F (Uexp v) cut η K rm stride a).coeff i j p

theorem actualOldNativeBandErrorPathFieldC2_432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    actualNativePathFieldC2_432 (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorPathField432 F cut η K rm stride a):=by
  intro i j p c d
  exact actualOldNativeDirectBandErrorCoeffSmooth432 F cut η K rm stride a i j p c d

/-- Genuine C² actual complete coarse binomial error bank. Common
quarter and derivative numerical row/column budgets are explicit and
come from the original beforeperiod Fourier envelopes; no fitted
physical derivative or independently chosen paths. -/
theorem actualOldNativeBandErrorBinomialPhysicalC2_432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hR:0<R)(hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite n)(η K:ℝ)(hη:0<η)(hK:0<K)(hRcap:R≤K*η/36)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
    (b c:ℝ≥0∞)(hb:b≠⊤)(hc:c≠⊤)
    (h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a).e0) (1/4))
    (h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a).e1) b)
    (h2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
      (actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a).e2) c)
    (i j:Spin)(u w:Fin 3):
    let A:=actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a
    let f:=actualOldNativeBandErrorPathField432 F cut η K rm stride a
    let V:=ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 A.pow
    let FF:=actualNativePathFieldSeries432 A.pow actualOldNativeBandBinomialCoefficient432
      (actualNativePathFieldPow432 A f)
    ContDiffOn ℝ 2 (fun x=>∑'p:V.Path i j,FF i j p x u w) (Metric.ball (0:X) R):=by
  let A:=actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a
  let f:=actualOldNativeBandErrorPathField432 F cut η K rm stride a
  let P:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a
  let s:=Metric.ball (0:X) R
  have hs:IsOpen s:=Metric.isOpen_ball
  have hconn:IsPreconnected s:=(convex_ball (0:X) R).isPreconnected
  have hx0:(0:X)∈s:=Metric.mem_ball_self hR
  have hW:∀i j p,1≤A.weight i j p:=by
    intro i j p
    dsimp [A,actualOldNativeBandError432]
    apply Real.one_le_exp
    positivity
  apply actualNativeQuarterBinomialFieldC2_432 A f P s hs hconn 0 hx0
    (actualOldNativeBandErrorPathFieldC2_432 F cut η K rm stride a) hW b c hb hc h0 h1 h2
  · intro i j p u w x hx
    have hn:‖x‖<R:=by simpa [s,Metric.mem_ball,dist_zero_right] using hx
    have h:=actualOldNativeBandErrorPathLineValueJet432 F R B C hB hC hFrame cut η K hη hK rm stride a
      x 0 hn.le (by simp) (hn.trans_le hRcap) i j p u w
    have hv:=h.1
    change ‖(actualOldNativeBandError432 F (Uexp (x+(0:ℝ) • (0:X))) cut η K rm stride a).coeff i j p u w‖≤P.e0 i j p u w at hv
    rw [zero_smul,add_zero] at hv
    exact hv
  · intro i j p u w x hx v hv
    have hn:‖x‖<R:=by simpa [s,Metric.mem_ball,dist_zero_right] using hx
    exact (actualOldNativeBandErrorPathLineValueJet432 F R B C hB hC hFrame cut η K hη hK rm stride a
      x v hn.le hv (hn.trans_le hRcap) i j p u w).2.1
  · intro i j p u w x hx v hv
    have hn:‖x‖<R:=by simpa [s,Metric.mem_ball,dist_zero_right] using hx
    exact (actualOldNativeBandErrorPathLineValueJet432 F R B C hB hC hFrame cut η K hη hK rm stride a
      x v hn.le hv (hn.trans_le hRcap) i j p u w).2.2
#print axioms actualOldNativeBandErrorPathFieldC2_432
#print axioms actualOldNativeBandErrorBinomialPhysicalC2_432
end
end Step17Source.Occupied.Marked
