import ActualOldNativeLocalPrimitiveChart432
import ActualOldNativeDirectSmoothCorrectorFieldWeight432
import ActualNativeCommonFieldPullback432
import ActualNativePathFieldEvaluation432
import ActualOldNativeRootLogPathRead432
import ActualOldOrdinaryGramContourInverse432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "X" => (Link n×Fin 3→ℝ)
local notation "Y" => (Link m×Fin 3→ℝ)
local notation "Chart" => ActualOldNativeLocalPrimitiveChart432 n m
local notation "Read" => ActualOldNativeLocalPrimitiveRead432 n m
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))
def actualNativeLocalColumnCLM432:Chart→L[ℝ]X:=
  ContinuousLinearMap.fst ℝ X (X×Y)
def actualNativeLocalAlignedCLM432:Chart→L[ℝ]X:=
  (ContinuousLinearMap.fst ℝ X Y).comp (ContinuousLinearMap.snd ℝ X (X×Y))
def actualNativeLocalCoarseCLM432:Chart→L[ℝ]Y:=
  (ContinuousLinearMap.snd ℝ X Y).comp (ContinuousLinearMap.snd ℝ X (X×Y))
theorem actualNativeLocalColumnCLMNorm432:‖actualNativeLocalColumnCLM432 (n:=n) (m:=m)‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v.1‖≤1*‖v‖
  rw [one_mul,Prod.norm_def]
  exact le_max_left _ _
theorem actualNativeLocalAlignedCLMNorm432:‖actualNativeLocalAlignedCLM432 (n:=n) (m:=m)‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v.2.1‖≤1*‖v‖
  rw [one_mul,Prod.norm_def,Prod.norm_def]
  exact (le_max_left _ _).trans (le_max_right _ _)
theorem actualNativeLocalCoarseCLMNorm432:‖actualNativeLocalCoarseCLM432 (n:=n) (m:=m)‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v.2.2‖≤1*‖v‖
  rw [one_mul,Prod.norm_def,Prod.norm_def]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem actualNativeLocalColumnBall432(R:ℝ):
    MapsTo (actualNativeLocalColumnCLM432 (n:=n) (m:=m)) (Metric.ball (0:Chart) R) (Metric.closedBall (0:X) R):=by
  intro v hv
  simp only [Metric.mem_ball,dist_zero_right] at hv
  simp only [Metric.mem_closedBall,dist_zero_right]
  change ‖v.1‖≤R
  have h:‖v.1‖≤‖v‖:=by rw [Prod.norm_def];exact le_max_left _ _
  exact (h.trans_lt hv).le
theorem actualNativeLocalAlignedBall432(R:ℝ):
    MapsTo (actualNativeLocalAlignedCLM432 (n:=n) (m:=m)) (Metric.ball (0:Chart) R) (Metric.ball (0:X) R):=by
  intro v hv
  simp only [Metric.mem_ball,dist_zero_right] at hv ⊢
  change ‖v.2.1‖<R
  have h:‖v.2.1‖≤‖v‖:=by rw [Prod.norm_def,Prod.norm_def];exact (le_max_left _ _).trans (le_max_right _ _)
  exact h.trans_lt hv
theorem actualNativeLocalCoarseBall432(R:ℝ):
    MapsTo (actualNativeLocalCoarseCLM432 (n:=n) (m:=m)) (Metric.ball (0:Chart) R) (Metric.ball (0:Y) R):=by
  intro v hv
  simp only [Metric.mem_ball,dist_zero_right] at hv ⊢
  change ‖v.2.2‖<R
  have h:‖v.2.2‖≤‖v‖:=by rw [Prod.norm_def,Prod.norm_def];exact (le_max_right _ _).trans (le_max_right _ _)
  exact h.trans_lt hv

/-- Exact same actual old log contour and the quantitative Gram contour,
including the same real angle parameter and literal orientation. -/
theorem actualNativeRootLogGramContourPoint432(lo hi t:ℝ):
    actualOldNativeCompressionContourPoint432 lo hi t=actualOldOrdinaryGramContourPoint432 lo hi t:=by
  unfold actualOldNativeCompressionContourPoint432 actualOldOrdinaryGramContourPoint432
  congr 2
  ring

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cut:NativeSite n)(a:ℝ)
def actualNativeLocalSmoothField432:
    ActualNativePathField432 (actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rX a) Chart:=
  actualNativePathFieldPullback432 _ (actualOldNativeDirectSmoothPathField432 L hL hn cut rX a) actualNativeLocalColumnCLM432
def actualNativeLocalCorrectorField432(ζ:ℂ):
    ActualNativePathField432 (actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cut rX a) Chart:=
  actualNativePathFieldPullback432 _ (actualOldNativeDirectCorrectorPathField432 1 L (by decide) hL hn ζ cut rX a) actualNativeLocalColumnCLM432
theorem actualNativeLocalSmoothFieldAt432(v:Chart):
    actualNativePathFieldAt432 _ (actualNativeLocalSmoothField432 L hL hn cut a) v=
    actualOldNativeSmoothColorColumn432 L hL hn (actualOldNativeLocalPrimitiveExp432 v).Vcolumn cut rX a:=rfl
theorem actualNativeLocalCorrectorFieldAt432(ζ:ℂ)(v:Chart):
    actualNativePathFieldAt432 _ (actualNativeLocalCorrectorField432 L hL hn cut a ζ) v=
    actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (actualOldNativeLocalPrimitiveExp432 v).Vcolumn cut rX a:=rfl
theorem actualNativeLocalSmoothJet432(R B C:ℝ)(hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C):
    let S:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rX a
    let P:=actualNativeFlatScalarWordJetEnvelope432 S (4*(B+C+B^2)) (by positivity) (fun i j p=>(actualOldNativeSmoothPathRoute432 L p).length)
    ActualNativeCommonFieldJetBound432 S (actualNativeLocalSmoothField432 L hL hn cut a) P (Metric.ball (0:Chart) R):=
  (actualOldNativeDirectSmoothCommonFieldJet432 R B C hB hC hFrame L hL hn cut rX a).pullback
    actualNativeLocalColumnCLM432 actualNativeLocalColumnCLMNorm432 _ (actualNativeLocalColumnBall432 R)
theorem actualNativeLocalCorrectorJet432(ζ:ℂ)(R B C:ℝ)(hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C):
    let S:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cut rX a
    let P:=actualNativeFlatScalarWordJetEnvelope432 S (4*(B+C+B^2)) (by positivity) (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    ActualNativeCommonFieldJetBound432 S (actualNativeLocalCorrectorField432 L hL hn cut a ζ) P (Metric.ball (0:Chart) R):=
  (actualOldNativeDirectCorrectorCommonFieldJet432 R B C hB hC hFrame 1 L (by decide) hL hn ζ cut rX a).pullback
    actualNativeLocalColumnCLM432 actualNativeLocalColumnCLMNorm432 _ (actualNativeLocalColumnBall432 R)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalColumnCLMNorm432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalAlignedCLMNorm432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalCoarseCLMNorm432
#print axioms Step17Source.Occupied.Marked.actualNativeRootLogGramContourPoint432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalSmoothFieldAt432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalCorrectorFieldAt432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalSmoothJet432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalCorrectorJet432
