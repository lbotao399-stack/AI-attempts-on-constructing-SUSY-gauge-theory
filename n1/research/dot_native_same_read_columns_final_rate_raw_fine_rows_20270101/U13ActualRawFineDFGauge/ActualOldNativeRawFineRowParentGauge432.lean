import ActualOldNativeCopiedDFParentGauge432
import ActualOldNativeCopiedEllParentGauge432
import ActualOldNativeFineContourRawSumGauge432
/-! Actual copied fine raw rows, both primary DF and corrected-history
contour ell·DF, under the true parent gauge, with all colors retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
open scoped Matrix BigOperators
open Matrix
set_option maxHeartbeats 2500000
local notation "H" => ActualOldNativeAffineChannel432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "X[" V "," W "," h "]" => actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut h
local notation "Raw[" V "," W "]" => actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut
local notation "DF[" V "," h "]" => actualOldNativeAllChannelPhysicalDF432 (step:=step) (N:=N) V h

theorem actualOldNativeRawFineRowParentGauge432(g:Site M.val→SU2)(V W W':Config M.val)(h:H)
    (f:RegisteredFace N.val)(i:Fin 2)(c:Fin 3)(q:ActualOldDirectCol432 N):
    let V':=actualOldLocalGaugeField432 g V
    let gs:=fun x:Site N.val=>g (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
    (∑k:Fin 3,adjColor (g (physicalParent (m:=M.val) step.L q.1.1)) k q.2*
      Raw[V',W'] (h,.inl (f,i,c)) (q.1,k))=
      ∑k:Fin 3,adjColor (gs f.1) c k*Raw[V,W] (h,.inl (f,i,k)) q:=by
  intro V' gs
  let Rq:=fun k:Fin 3=>adjColor (g (physicalParent (m:=M.val) step.L q.1.1)) k q.2
  let D:=fun u:RegisteredFace N.val=>fun d:Fin 3=>DF[V,h] u d q
  let D':=fun u:RegisteredFace N.val=>fun d:Fin 3=>∑k:Fin 3,Rq k*DF[V',h] u d (q.1,k)
  have hd:∀u,D' u=actualOldNativeAdjointReal432 (gs u.1)*ᵥD u:=by
    intro u;funext d
    exact actualOldNativeCopiedDFParentGauge432 (hNM:=hNM) g V h u d q
  by_cases hi:i=0
  · simp only [actualOldNativeAllChannelRawL432,hi,if_true]
    calc
      _=(Real.sqrt (1/384:ℝ)*Real.sqrt row.cdfine)*D' f c:=by
        unfold D';simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
      _=(Real.sqrt (1/384:ℝ)*Real.sqrt row.cdfine)*(actualOldNativeAdjointReal432 (gs f.1)*ᵥD f) c:=by rw [hd]
      _=_:=by simp [Matrix.mulVec,dotProduct,D,actualOldNativeAdjointReal432,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
  · let E:=fun u:RegisteredFace N.val=>Matrix.of (fun c d=>(X[V,W,h]).ell (f,c) (u,d))
    let E':=fun u:RegisteredFace N.val=>Matrix.of (fun c d=>(X[V',W',h]).ell (f,c) (u,d))
    have hE:∀u,E' u=actualOldNativeAdjointReal432 (gs f.1)*E u*(actualOldNativeAdjointReal432 (gs u.1))ᵀ:=
      fun u=>actualOldNativeCopiedEllParentGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut g V W W' h f u
    simp only [actualOldNativeAllChannelRawL432,hi,if_false]
    exact actualOldNativeFineContourRawSumGauge432 (gs f.1) (fun u:RegisteredFace N.val=>gs u.1) E E' D
      (fun u d k=>DF[V',h] u d (q.1,k)) Rq (Real.sqrt (1/384:ℝ)) c hE
      (fun u d=>congrFun (hd u) d)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFineRowParentGauge432
