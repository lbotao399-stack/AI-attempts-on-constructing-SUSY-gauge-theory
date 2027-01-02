import ActualOldNativeDirectSignedWordExpSmooth432
import ActualOldNativeSmoothColumnPaths432
import ActualOldNativeCompressionCorrectorPaths432
import ActualOldNativeAdjointWordTraceJet432
import ActualOldNativeSmoothColumnFullPrice432
import ActualOldNativeFirstW1CorrectorFullRow432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeDirectSmoothColumnCoeffSmooth432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (i:ActualOldNativeSpinSite432 n)(j:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 L)(c d:Fin 3):
    ContDiff ℝ 2 (fun v:E=>(actualOldNativeSmoothColorColumn432 L hL hn (Uexp v) cut rm a).coeff i j p c d):=by
  unfold actualOldNativeSmoothColorColumn432
  dsimp only
  by_cases h:endSigned i.1 (actualOldNativeSmoothPathRoute432 L p)=fineCenter L hL hn j.1 ∧ i.2=j.2
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact contDiff_const.mul ((actualOldNativeDirectAdjointWordExpSmooth432 i.1 (actualOldNativeSmoothPathRoute432 L p) c d).of_le (by simp))
  · simp only [if_neg h,Matrix.zero_apply];exact contDiff_const
theorem actualOldNativeDirectCorrectorCoeffSmooth432
    (W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)(ζ:ℂ)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (i j:ActualOldNativeSpinCompression432 n m)(p:LiftVector)(c d:Fin 3):
    ContDiff ℝ 2 (fun v:E=>(actualOldNativeCompressionCorrector432 W L hW hL hn ζ (Uexp v) cut rm a).coeff i j p c d):=by
  unfold actualOldNativeCompressionCorrector432
  dsimp only
  by_cases h:endSigned (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (actualOldNativeCompressionLift432 L hL i j p))=actualOldNativeCompressionFineSite432 L hL hn j
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact contDiff_const.mul ((actualOldNativeDirectAdjointWordExpSmooth432 (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)) c d).of_le (by simp))
  · simp only [if_neg h,Matrix.zero_apply];exact contDiff_const
theorem actualOldNativeDirectAdjointScaledLineJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(x:Site n)(q:List Step)(c d:Fin 3)(s:ℂ)
    (k:ℕ)(hk:k=1∨k=2):
    ‖iteratedDeriv k (fun t:ℝ=>s*actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x q) c d) 0‖≤
      ‖s‖*(4*(B+C+B^2)*(1+(q.length:ℝ))^2):=by
  rw [iteratedDeriv_const_mul_field,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h:=actualOldNativeDirectAdjointWordLineJet432 R B C hB hC hFrame v u hv hu x q c d
  have hlen:0≤(q.length:ℝ):=by positivity
  rcases hk with rfl|rfl
  · rw [iteratedDeriv_one]
    exact h.1.trans (by
      have hh:(q.length:ℝ)≤(1+(q.length:ℝ))^2:=by nlinarith [sq_nonneg (q.length:ℝ)]
      exact (mul_le_mul_of_nonneg_left hh (show 0≤2*B by positivity)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (sq_nonneg _)))
  · exact h.2.trans (by
      have hl1:(q.length:ℝ)≤(1+(q.length:ℝ))^2:=by nlinarith [sq_nonneg (q.length:ℝ)]
      have hl2:(q.length:ℝ)^2≤(1+(q.length:ℝ))^2:=by nlinarith
      have h1:=mul_le_mul_of_nonneg_left hl1 (show 0≤2*C by positivity)
      have h2:=mul_le_mul_of_nonneg_left hl2 (show 0≤4*B^2 by positivity)
      have h3:=mul_le_mul_of_nonneg_right (show 2*C+4*B^2≤4*(B+C+B^2) by nlinarith) (sq_nonneg (1+(q.length:ℝ)))
      nlinarith only [h1,h2,h3])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectSmoothColumnCoeffSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectCorrectorCoeffSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectAdjointScaledLineJet432
