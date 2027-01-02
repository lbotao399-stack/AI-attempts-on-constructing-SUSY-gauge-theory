import ActualOldNativeDirectSmoothCorrectorCoeffJet432
import ActualNativePathCommonJetEnvelope432
import ActualOldNativeFirstW1CoarseBandPureWeak432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedVariables false
set_option quotPrecheck false
set_option maxHeartbeats 600000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeDirectSmoothFlatScalar432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
 (i:ActualOldNativeSpinSite432 n)(j:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 L):
 ‖(actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a).coeff i j p 0 0‖=
   if actualOldNativeSmoothColumnHit432 L hL hn i j p then ‖actualOldNativeSmoothColumnScalar432 L‖ else 0:=by
  let q:=actualOldNativeSmoothPathRoute432 L p
  have ht:signedTransport (fun _=>1) i.1 q=1:=actualOldNativeIdentityTransport432 i.1 q
  by_cases h:actualOldNativeSmoothColumnHit432 L hL hn i j p
  · change endSigned i.1 q=fineCenter L hL hn j.1 ∧ i.2=j.2 at h
    have h':actualOldNativeSmoothColumnHit432 L hL hn i j p:=h
    rw [if_pos h']
    change ‖(if endSigned i.1 q=fineCenter L hL hn j.1 ∧ i.2=j.2 then
       (actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 q)) • actualOldNativeAdjointBlock432 (signedTransport (fun _=>1) i.1 q) else 0) 0 0‖=_
    rw [if_pos h,ht,show actualOldNativeAdjointBlock432 (1:SU2)=1 from adjoint_one]
    simp [Matrix.smul_apply,actualOldNativeCorrectorAPNorm432,norm_mul]
  · change ¬(endSigned i.1 q=fineCenter L hL hn j.1 ∧ i.2=j.2) at h
    have h':¬actualOldNativeSmoothColumnHit432 L hL hn i j p:=h
    rw [if_neg h']
    change ‖(if endSigned i.1 q=fineCenter L hL hn j.1 ∧ i.2=j.2 then
       (actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 q)) • actualOldNativeAdjointBlock432 (signedTransport (fun _=>1) i.1 q) else 0) 0 0‖=_
    simp [if_neg h]

theorem actualOldNativeDirectCorrectorFlatScalar432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
 (ζ:ℂ)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
 (i j:ActualOldNativeSpinCompression432 n m)(p:LiftVector):
 ‖(actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a).coeff i j p 0 0‖=
   if actualOldNativeFirstCorrectorHit432 L hL hn i j p then
     ‖actualOldNativeCellResolventFourier432 W L hW hL ζ p
      (actualOldNativeCompressionCellIndex432 L hL i) (actualOldNativeCompressionCellIndex432 L hL j)‖ else 0:=by
  let x:=actualOldNativeCompressionFineSite432 L hL hn i
  let q:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)
  let F:=actualOldNativeCellResolventFourier432 W L hW hL ζ p
      (actualOldNativeCompressionCellIndex432 L hL i) (actualOldNativeCompressionCellIndex432 L hL j)
  have ht:signedTransport (fun _=>1) x q=1:=actualOldNativeIdentityTransport432 x q
  by_cases h:actualOldNativeFirstCorrectorHit432 L hL hn i j p
  · rw [if_pos h]
    change endSigned x q=actualOldNativeCompressionFineSite432 L hL hn j at h
    change ‖(if endSigned x q=actualOldNativeCompressionFineSite432 L hL hn j then
       (F*actualOldNativeCutReadPhase432 cut (actualRouteReads x q)) • actualOldNativeAdjointBlock432 (signedTransport (fun _=>1) x q) else 0) 0 0‖=‖F‖
    rw [if_pos h,ht,show actualOldNativeAdjointBlock432 (1:SU2)=1 from adjoint_one]
    simp [Matrix.smul_apply,actualOldNativeCorrectorAPNorm432,norm_mul]
  · rw [if_neg h]
    change ¬(endSigned x q=actualOldNativeCompressionFineSite432 L hL hn j) at h
    change ‖(if endSigned x q=actualOldNativeCompressionFineSite432 L hL hn j then
       (F*actualOldNativeCutReadPhase432 cut (actualRouteReads x q)) • actualOldNativeAdjointBlock432 (signedTransport (fun _=>1) x q) else 0) 0 0‖=_
    simp [if_neg h]


theorem actualOldNativeDirectSmoothCommonValueJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (i:ActualOldNativeSpinSite432 n)(j:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 L)
    (c d:Fin 3):
    let f:=fun t:ℝ=>(actualOldNativeSmoothColorColumn432 L hL hn (Uexp (v+t • u)) cut rm a).coeff i j p c d
    let M:=‖(actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a).coeff i j p 0 0‖
    let K:=4*(B+C+B^2)*(1+((actualOldNativeSmoothPathRoute432 L p).length:ℝ))^2
    ‖f 0‖≤M ∧ ‖deriv f 0‖≤M*K ∧ ‖iteratedDeriv 2 f 0‖≤M*K:=by
  let q:=actualOldNativeSmoothPathRoute432 L p
  let S:=actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 q)
  let f:=fun t:ℝ=>(actualOldNativeSmoothColorColumn432 L hL hn (Uexp (v+t • u)) cut rm a).coeff i j p c d
  rw [actualOldNativeDirectSmoothFlatScalar432]
  by_cases h:actualOldNativeSmoothColumnHit432 L hL hn i j p
  · rw [if_pos h]
    change endSigned i.1 q=fineCenter L hL hn j.1 ∧ i.2=j.2 at h
    have hf:f=fun t:ℝ=>S*actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) i.1 q) c d:=by
      funext t
      unfold f
      dsimp only [actualOldNativeSmoothColorColumn432]
      rw [if_pos h]
      rfl
    change ‖f 0‖≤_ ∧ ‖deriv f 0‖≤_ ∧ ‖iteratedDeriv 2 f 0‖≤_
    rw [hf]
    have hS:‖S‖=‖actualOldNativeSmoothColumnScalar432 L‖:=by
      unfold S;rw [norm_mul,actualOldNativeCorrectorAPNorm432,mul_one]
    rw [←hS]
    refine ⟨?_,?_,?_⟩
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (actualOldNativeCorrectorAdjointEntry432 _ c d)
    · simpa only [iteratedDeriv_one] using actualOldNativeDirectAdjointScaledLineJet432 R B C hB hC hFrame v u hv hu i.1 q c d S 1 (Or.inl rfl)
    · exact actualOldNativeDirectAdjointScaledLineJet432 R B C hB hC hFrame v u hv hu i.1 q c d S 2 (Or.inr rfl)
  · rw [if_neg h]
    change ¬(endSigned i.1 q=fineCenter L hL hn j.1 ∧ i.2=j.2) at h
    have hf:f=fun _=>0:=by
      funext t
      unfold f
      dsimp only [actualOldNativeSmoothColorColumn432]
      rw [if_neg h]
      rfl
    change ‖f 0‖≤_ ∧ ‖deriv f 0‖≤_ ∧ ‖iteratedDeriv 2 f 0‖≤_
    rw [hf]
    simp [iteratedDeriv_const]

theorem actualOldNativeDirectCorrectorCommonValueJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)(ζ:ℂ)
    (cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (i j:ActualOldNativeSpinCompression432 n m)(p:LiftVector)
    (c d:Fin 3):
    let f:=fun t:ℝ=>(actualOldNativeCompressionCorrector432 W L hW hL hn ζ (Uexp (v+t • u)) cut rm a).coeff i j p c d
    let M:=‖(actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a).coeff i j p 0 0‖
    let K:=4*(B+C+B^2)*(1+((canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length:ℝ))^2
    ‖f 0‖≤M ∧ ‖deriv f 0‖≤M*K ∧ ‖iteratedDeriv 2 f 0‖≤M*K:=by
  let q:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)
  let x:=actualOldNativeCompressionFineSite432 L hL hn i
  let F:=actualOldNativeCellResolventFourier432 W L hW hL ζ p (actualOldNativeCompressionCellIndex432 L hL i) (actualOldNativeCompressionCellIndex432 L hL j)
  let S:=F*actualOldNativeCutReadPhase432 cut (actualRouteReads x q)
  let f:=fun t:ℝ=>(actualOldNativeCompressionCorrector432 W L hW hL hn ζ (Uexp (v+t • u)) cut rm a).coeff i j p c d
  rw [actualOldNativeDirectCorrectorFlatScalar432]
  by_cases h:actualOldNativeFirstCorrectorHit432 L hL hn i j p
  · rw [if_pos h]
    change endSigned x q=actualOldNativeCompressionFineSite432 L hL hn j at h
    have hf:f=fun t:ℝ=>S*actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x q) c d:=by
      funext t
      unfold f
      dsimp only [actualOldNativeCompressionCorrector432]
      rw [if_pos h]
      rfl
    change ‖f 0‖≤_ ∧ ‖deriv f 0‖≤_ ∧ ‖iteratedDeriv 2 f 0‖≤_
    rw [hf]
    have hS:‖S‖=‖F‖:=by
      unfold S;rw [norm_mul,actualOldNativeCorrectorAPNorm432,mul_one]
    rw [←hS]
    refine ⟨?_,?_,?_⟩
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (actualOldNativeCorrectorAdjointEntry432 _ c d)
    · simpa only [iteratedDeriv_one] using actualOldNativeDirectAdjointScaledLineJet432 R B C hB hC hFrame v u hv hu x q c d S 1 (Or.inl rfl)
    · exact actualOldNativeDirectAdjointScaledLineJet432 R B C hB hC hFrame v u hv hu x q c d S 2 (Or.inr rfl)
  · rw [if_neg h]
    change ¬(endSigned x q=actualOldNativeCompressionFineSite432 L hL hn j) at h
    have hf:f=fun _=>0:=by
      funext t
      unfold f
      dsimp only [actualOldNativeCompressionCorrector432]
      rw [if_neg h]
      rfl
    change ‖f 0‖≤_ ∧ ‖deriv f 0‖≤_ ∧ ‖iteratedDeriv 2 f 0‖≤_
    rw [hf]
    simp [iteratedDeriv_const]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectSmoothFlatScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectCorrectorFlatScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectSmoothCommonValueJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectCorrectorCommonValueJet432
