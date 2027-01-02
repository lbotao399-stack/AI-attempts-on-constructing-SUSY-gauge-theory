import ActualOldNativeDirectCompensatingWordJet432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal Topology Matrix.Norms.L2Operator
open Set
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Comp" => ActualOldNativeSpinCompression432 n m
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))

variable (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (U0:Config n)(rm:Link n→List Read)(a:ℝ)
local notation "Ares" => actualOldNativeCompressionGroupedResidual432 F L hL hn U0 rm a

/-- The same original flat coefficient times its literal canonical
compensating route, on the complete original raw occurrence label.
No canonical route is independently chosen. -/
def actualOldNativeGroupedCompensatorField432:ActualNativePathField432 Ares E:=
  fun i j p v=>F.flat.coeff i j (F.shape i j p)*
    actualOldNativeAdjointBlock432 (signedTransport (Uexp v) (actualOldNativeCompressionFineSite432 L hL hn i)
      (canonicalRoute (F.raw.lift i j p)))

def actualOldNativeGroupedCompensatorEnvelope432(K:ℝ)(hK:0≤K):ActualNativeCommonPathJetEnvelope432 Ares where
  e0 i j p c _:=∑d:Fin 3,‖F.flat.coeff i j (F.shape i j p) c d‖
  e1 i j p c _:=K*(1+((canonicalRoute (F.raw.lift i j p)).length:ℝ))^2*
    (∑d:Fin 3,‖F.flat.coeff i j (F.shape i j p) c d‖)
  e2 i j p c _:=K*(1+((canonicalRoute (F.raw.lift i j p)).length:ℝ))^2*
    (∑d:Fin 3,‖F.flat.coeff i j (F.shape i j p) c d‖)
  pos0 i j p c d:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  pos1 i j p c d:=mul_nonneg (mul_nonneg hK (sq_nonneg _)) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  pos2 i j p c d:=mul_nonneg (mul_nonneg hK (sq_nonneg _)) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))

theorem actualOldNativeGroupedCompensatorCommonBound432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C):
    ActualNativeCommonFieldJetBound432 Ares (actualOldNativeGroupedCompensatorField432 F L hL hn U0 rm a)
      (actualOldNativeGroupedCompensatorEnvelope432 F L hL hn U0 rm a (4*(B+C+B^2)) (by positivity))
      (Metric.closedBall (0:E) R):=by
  constructor
  · intro i j p c d
    exact actualOldNativeDirectCompensatingWordSmooth432
      (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (F.raw.lift i j p))
      (F.flat.coeff i j (F.shape i j p)) c d
  · intro i j p c d x hx
    have hR:‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have h:= (actualOldNativeDirectCompensatingWordJet432 R B C hB hC hFrame x 0 hR (by simp)
      (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (F.raw.lift i j p))
      (F.flat.coeff i j (F.shape i j p)) c d).1
    simpa [actualOldNativeGroupedCompensatorField432,actualOldNativeGroupedCompensatorEnvelope432] using h
  · intro i j p c d x hx u hu
    have hR:‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have h:= (actualOldNativeDirectCompensatingWordJet432 R B C hB hC hFrame x u hR hu
      (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (F.raw.lift i j p))
      (F.flat.coeff i j (F.shape i j p)) c d).2.1
    simpa [actualOldNativeGroupedCompensatorField432,actualOldNativeGroupedCompensatorEnvelope432,mul_comm,mul_left_comm,mul_assoc] using h
  · intro i j p c d x hx u hu
    have hR:‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have h:= (actualOldNativeDirectCompensatingWordJet432 R B C hB hC hFrame x u hR hu
      (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (F.raw.lift i j p))
      (F.flat.coeff i j (F.shape i j p)) c d).2.2
    simpa [actualOldNativeGroupedCompensatorField432,actualOldNativeGroupedCompensatorEnvelope432,mul_comm,mul_left_comm,mul_assoc] using h
#print axioms actualOldNativeGroupedCompensatorCommonBound432
end
end Step17Source.Occupied.Marked
