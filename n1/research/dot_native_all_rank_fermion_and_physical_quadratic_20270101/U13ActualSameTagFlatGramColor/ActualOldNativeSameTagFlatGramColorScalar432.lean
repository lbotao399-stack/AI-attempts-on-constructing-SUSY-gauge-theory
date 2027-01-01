import ActualOldNativeFlatRawRowColorScalar432
import ActualOldNativeSameTagEmptyFlatGram432
import ActualOldNativeGroupedColorLinearCancel432
/-! The actual original same-tag flat selected A.L is scalar in
color on each physical row, including the full contour ell*DF
channel, all H signed rows and actual color-blind selector. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "R" => actualOldNativeAllChannelRawL432 (hNM:=hNM) T (1:Config M.val) axialDecode member decode
  δF δQ Cn a b hδQ steps row v (1:Config M.val) cut

variable (tag:Site M.val→FrameOrder)(r:ℝ)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A"=>actualOldNativeSameTagEmptyFlatRows432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen

local notation "W"=>actualOldOrdinaryNativeWindows432 N M step.L (actualOldNativeEmptySeedSites432 (M:=M)) r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)
local notation "Gflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen
theorem actualOldNativeFlatGramColorScalar432(q q':Link N.val)(c d:Fin 3):
    Gflat (q,c) (q',d)=(if c=d then 1 else 0)*Gflat (q,0) (q',0):=by
  classical
  let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
  let Aflat:=A
  have hw:∀e a,(e,a)∈(W).active↔tree e=false:=by
    intro e a
    exact actualOldNativeSameTagEmptyFlatActive432 (hNM:=hNM) tag r e a
  have hf:=fun h f i c d q=>actualOldNativeFlatSelectedFineRowColorScalar432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen h f i c d q
  have hn:=fun h e c d q=>actualOldNativeFlatSelectedNoiseRowColorScalar432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen h e c d q
  have hFsum(h:H)(f:RegisteredFace N.val)(i:Fin 2)(a b:Fin 3):
      (∑k:Fin 3,(Aflat.L (h,.inl (f,i,k)) (q,a))*(Aflat.L (h,.inl (f,i,k)) (q',b)))=
      (if a=b then 1 else 0)*
        ((Aflat.L (h,.inl (f,i,0)) (q,0))*(Aflat.L (h,.inl (f,i,0)) (q',0))) :=by
    calc
      _=∑k:Fin 3,((if k=a then 1 else 0)*(Aflat.L (h,.inl (f,i,0)) (q,0)))*
          ((if k=b then 1 else 0)*(Aflat.L (h,.inl (f,i,0)) (q',0))):=by
        apply Finset.sum_congr rfl
        intro k _
        rw [hf h f i k a q,hf h f i k b q']
      _=_:=by by_cases hab:a=b <;> simp [hab,ite_mul,mul_ite,eq_comm]
  have hNsum(h:H)(e:Link M.val)(a b:Fin 3):
      (∑k:Fin 3,(Aflat.L (h,.inr (e,k)) (q,a))*(Aflat.L (h,.inr (e,k)) (q',b)))=
      (if a=b then 1 else 0)*
        ((Aflat.L (h,.inr (e,0)) (q,0))*(Aflat.L (h,.inr (e,0)) (q',0))) :=by
    calc
      _=∑k:Fin 3,((if k=a then 1 else 0)*(Aflat.L (h,.inr (e,0)) (q,0)))*
          ((if k=b then 1 else 0)*(Aflat.L (h,.inr (e,0)) (q',0))):=by
        apply Finset.sum_congr rfl
        intro k _
        rw [hn h e k a q,hn h e k b q']
      _=_:=by by_cases hab:a=b <;> simp [hab,ite_mul,mul_ite,eq_comm]
  unfold actualOldNativeSameTagEmptyFlatGram432 fullSelectedGram
  change (∑r, (W).coeff Aflat r (q,c)*(W).coeff Aflat r (q',d)) + _ =
    (if c=d then 1 else 0)*((∑r,(W).coeff Aflat r (q,0)*(W).coeff Aflat r (q',0))+_)
  simp only [Windows.coeff,hw,Fintype.sum_prod_type,Fintype.sum_sum_type,Prod.mk.injEq]
  by_cases hq:tree q=false <;> by_cases hq':tree q'=false
  · simp only [hq,hq',if_true,not_true_eq_false,false_and,if_false,add_zero]
    simp_rw [hFsum,hNsum]
    by_cases hc:c=d <;> simp [hc]
  · by_cases hc:c=d <;> simp [hq,hq',hc]
  · by_cases hc:c=d <;> simp [hq,hq',hc]
  · by_cases hc:c=d <;> simp [hq,hq',hc]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatGramColorScalar432
