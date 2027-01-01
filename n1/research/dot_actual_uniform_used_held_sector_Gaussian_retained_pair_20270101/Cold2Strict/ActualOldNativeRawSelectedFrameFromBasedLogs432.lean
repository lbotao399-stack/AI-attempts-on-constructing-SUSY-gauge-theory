import ActualOldNativeRawBasedMinUnique432

/-! Literal based physical compact minimizer to the historical raw
rooted frame. On the successful actual rawSiteOK event, a global
based minimum gives the same historical rooted frame after left
root-normalization and actual preliminary path dressing, provided
actual rooted uniqueness. This is a pointwise equality, not a
derivative or before-L uniform uniqueness claim. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(U:Config N.val)(y:Site M.val)
local notation "P" => fun i:I=>rawRoot432 G U y i (T.order y)
local notation "Wb" => actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y))

theorem actualOldNativeRawBasedMinRootedCost432(h:I→SU2)
    (hm:∀q,totalCost Wb (fun _=>1/24) h≤totalCost Wb (fun _=>1/24) q):
    ∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder)
      (fun i=>(h T.r0)⁻¹*h i*(P) i)≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q:=by
  intro q
  let f:=fun i:I=>(h T.r0)⁻¹*h i*(P) i
  have hCost:=actualOldNativeRawBasedCost432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y (T.order y)
  have he:(fun i=>f i*((P) i)⁻¹)=fun i=>(h T.r0)⁻¹*h i:=by
    funext i
    simp [f]
  calc
    totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) f=
      totalCost Wb (fun _=>1/24) (fun i=>f i*((P) i)⁻¹):=(hCost f).symm
    _=totalCost Wb (fun _=>1/24) h:=by rw [he,actualOldCompactCostCommonLeft432]
    _≤totalCost Wb (fun _=>1/24) (fun i=>q i*((P) i)⁻¹):=hm _
    _=totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q:=hCost q

theorem actualOldNativeRawSelectedFrameFromBasedMin432(h:I→SU2)
    (hm:∀q,totalCost Wb (fun _=>1/24) h≤totalCost Wb (fun _=>1/24) q)
    (hOK:rawSiteOK432 G U y)
    (hUnique:∀h k:I→SU2,h T.r0=1→k T.r0=1→
      (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
        totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→
      (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
        totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→h=k):
    ∀i:I,rawSelectedFrame432 G U a y i=(h T.r0)⁻¹*h i*(P) i:=by
  let f:=fun i:I=>(h T.r0)⁻¹*h i*(P) i
  have hRoot:(P) T.r0=1:=actualOldNativeSharedRawRootTransportOne432
    (hNM:=hNM) T axialDecode member decode δF δQ Cn U y (T.order y)
  have hf:f T.r0=1:=by simp [f,hRoot]
  have hC:=actualOldNativeRawBasedMinRootedCost432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y h hm
  have he:=hUnique (rawRootedMin432 G U y) f (rawRootedMinRoot432 G U y) hf
    (rawRootedMinCost432 G U y) hC
  intro i
  simp only [rawSelectedFrame432,if_pos hOK]
  exact congrFun he i

theorem actualOldNativeRawSelectedFrameFromBasedLogs432(z:FrameVec I)
    (hm:∀q,totalCost Wb (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
      totalCost Wb (fun _=>1/24) q)
    (hOK:rawSiteOK432 G U y)
    (hUnique:∀h k:I→SU2,h T.r0=1→k T.r0=1→
      (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
        totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→
      (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
        totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→h=k):
    ∀i:I,rawSelectedFrame432 G U a y i=
      actualFrameExpGroup (fun c=>-z (T.r0,c))*actualFrameExpGroup (fun c=>z (i,c))*(P) i:=by
  intro i
  rw [actualOldFrameExpGroupNegInv432]
  exact actualOldNativeRawSelectedFrameFromBasedMin432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn a U y (fun i=>actualFrameExpGroup (fun c=>z (i,c))) hm hOK hUnique i
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedFrameFromBasedLogs432
