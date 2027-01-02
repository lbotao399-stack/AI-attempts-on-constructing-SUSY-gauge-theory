import ActualOldNativeSmoothCorrectorCommonJetBudget432
import ActualOldNativeDirectFrameJetCap432
import ActualNativeCommonPathEvaluatedDerivativeBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Matrix.Norms.L2Operator ENNReal Topology
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "X" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:X) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))

/-- Complete evaluated signed row and column prices, written as one
predicate for the three genuine Fréchet orders. -/
def ActualNativeEvaluatedJetBudget432{I J:Type}(f:I→J→X→ℂ)(x:X)(B0 B1 B2:ℝ≥0∞):Prop:=
  (∀i,∑'j,ENNReal.ofReal ‖f i j x‖≤B0) ∧
  (∀j,∑'i,ENNReal.ofReal ‖f i j x‖≤B0) ∧
  (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤B1) ∧
  (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤B1) ∧
  (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*B2) ∧
  (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*B2)

theorem actualOldNativeSmoothEvaluatedDerivativeBudget432(R B C:ℝ)
    (hR:0<R)(hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)(ha:0≤a)
    (x:X)(hx:‖x‖<R):
    let K:=4*(B+C+B^2)
    let BR:=Real.exp (a*(16*L))*Real.sqrt L/(L:ℝ)^3
    let BC:=Real.exp (a*(16*L))*(L:ℝ)*Real.sqrt L
    let b:=ENNReal.ofReal (BR+BC)
    let d:=ENNReal.ofReal (K*(1+16*(L:ℝ))^2)
    ActualNativeEvaluatedJetBudget432 (fun i j y=>(actualOldNativeSmoothColorColumn432 L hL hn (Uexp y) cut rm a).signed i j) x (3*b) (3*(d*b)) (3*(d*b)):=by
  let K:=4*(B+C+B^2)
  have hK:0≤K:=by dsimp [K];positivity
  let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
  let F:=actualOldNativeDirectSmoothPathField432 L hL hn cut rm a
  let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
  let BR:=Real.exp (a*(16*L))*Real.sqrt L/(L:ℝ)^3
  let BC:=Real.exp (a*(16*L))*(L:ℝ)*Real.sqrt L
  let b:=ENNReal.ofReal (BR+BC)
  let d:=ENNReal.ofReal (K*(1+16*(L:ℝ))^2)
  let B0:=3*b
  let B1:=3*(d*b)
  let s:=Metric.ball (0:X) R
  let hF':=actualOldNativeDirectSmoothCommonFieldJet432 R B C hB hC hFrame L hL hn cut rm a
  have hF:ActualNativeCommonFieldJetBound432 A F P s:=⟨hF'.smooth,
    fun i j p c d y hy=>hF'.value i j p c d y (Metric.ball_subset_closedBall hy),
    fun i j p c d y hy u hu=>hF'.first i j p c d y (Metric.ball_subset_closedBall hy) u hu,
    fun i j p c d y hy u hu=>hF'.second i j p c d y (Metric.ball_subset_closedBall hy) u hu⟩
  have hW:∀i j p,1≤A.weight i j p:=by intro i j p; dsimp [A,actualOldNativeSmoothColorColumn432];apply Real.one_le_exp;positivity
  have hp:=actualOldNativeSmoothCommonJetBudget432 L hL hn cut rm a K ha hK
  have h0:B0≠⊤:=by dsimp [B0,b];finiteness
  have h1:B1≠⊤:=by dsimp [B1,b,d];finiteness
  have hx':x∈s:=by simpa [s,Metric.mem_ball,dist_zero_right] using hx
  exact actualNativeCommonPathEvaluatedDerivativeBudget432 A F P s Metric.isOpen_ball (convex_ball (0:X) R).isPreconnected
    0 (Metric.mem_ball_self hR) hF hW B0 B1 B1 h0 h1 h1 hp.1 hp.2.1 hp.2.2 x hx'

/-- Actual original W=1 compression corrector (ζ=0). Uniform η,C and
genuine frame jets before L and volume; explicit polynomial-in-L prices. -/
theorem actualOldNativeFirstW1CorrectorEvaluatedDerivativeBudget432:
    ∃η C K:ℝ,0<η∧0<C∧0<K∧∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)(Read:Type)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ),
      0≤a→a≤η/(4*(L:ℝ)^3)→∀x:Link n×Fin 3→ℝ,‖x‖<1→
      let b:=ENNReal.ofReal (C*(L:ℝ)^14)
      let s:=η/(4*(L:ℝ)^3)
      let d:=ENNReal.ofReal (K*(2*Real.exp s/s^2))
      ActualNativeEvaluatedJetBudget432 (fun i j y=>(actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0
        (fun e=>actualFrameExpGroup (fun c=>y (e,c))) cut rm a).signed i j) x (3*b) (3*(d*b)) (3*(d*b)):=by
  obtain ⟨η,C,hη,hC,hAll⟩:=actualOldNativeFirstW1CorrectorCommonJetBudget432
  obtain ⟨B,Cf,hB,hCf,hFrame⟩:=actualOldNativeDirectFrameJetCap432 1
  let K:=4*(B+Cf+B^2)
  have hK:0<K:=by dsimp [K];positivity
  refine ⟨η,C,K,hη,hC,hK,?_⟩
  intro L hL ho h3 n m hn0 hm0 hn Read cut rm a ha haL x hx
  let Y:=Link n×Fin 3→ℝ
  let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0 (fun _=>1) cut rm a
  let F:=actualOldNativeDirectCorrectorPathField432 1 L (by decide) hL hn 0 cut rm a
  let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK.le (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
  let b:=ENNReal.ofReal (C*(L:ℝ)^14)
  let r:=η/(4*(L:ℝ)^3)
  let d:=ENNReal.ofReal (K*(2*Real.exp r/r^2))
  let B0:=3*b
  let B1:=3*(d*b)
  let s:=Metric.ball (0:Y) 1
  let hF':=actualOldNativeDirectCorrectorCommonFieldJet432 1 B Cf hB hCf hFrame 1 L (by decide) hL hn 0 cut rm a
  have hF:ActualNativeCommonFieldJetBound432 A F P s:=⟨hF'.smooth,
    fun i j p c d y hy=>hF'.value i j p c d y (Metric.ball_subset_closedBall hy),
    fun i j p c d y hy u hu=>hF'.first i j p c d y (Metric.ball_subset_closedBall hy) u hu,
    fun i j p c d y hy u hu=>hF'.second i j p c d y (Metric.ball_subset_closedBall hy) u hu⟩
  have hW:∀i j p,1≤A.weight i j p:=by intro i j p; dsimp [A,actualOldNativeCompressionCorrector432];apply Real.one_le_exp;positivity
  have hp:=hAll L hL ho h3 n m hn Read cut rm a K ha hK.le haL
  have h0:B0≠⊤:=by dsimp [B0,b];finiteness
  have h1:B1≠⊤:=by dsimp [B1,b,d];finiteness
  have hx':x∈s:=by simpa [s,Metric.mem_ball,dist_zero_right] using hx
  exact actualNativeCommonPathEvaluatedDerivativeBudget432 A F P s Metric.isOpen_ball (convex_ball (0:Y) 1).isPreconnected
    0 (Metric.mem_ball_self zero_lt_one) hF hW B0 B1 B1 h0 h1 h1 hp.1 hp.2.1 hp.2.2 x hx'
#print axioms actualOldNativeSmoothEvaluatedDerivativeBudget432
#print axioms actualOldNativeFirstW1CorrectorEvaluatedDerivativeBudget432
end
end Step17Source.Occupied.Marked
