import ActualOldNativeAllChannelGoodAffineRows432
import ActualOldNativeGoodCarryCandidates432
/-! Exact original selected good-side affine f now uses the literal
registered finite geometric carry candidate roster, not numerical
nonzero support. All excluded M entries proved zero; actual good
coarse face mask/chord remains literal no-Bad premise. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualNativeCurvatureChord851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(W:Config M.val)(cut:ℕ)


local notation "X" h=>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut h
variable (sf:H→RegisteredFace N.val→Bool)(sb:H→RegisteredBond M.val→Bool)
  (frozenVec:ActualOldDirectCol432 N→ℝ)

local notation "A"=>actualOldNativeAllChannelSelectedAffineRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut sf sb frozenVec
local notation "gate" r=> (match r.2 with | .inl (f,_,_)=>sf r.1 f | .inr (e,_)=>sb r.1 e)


def actualOldNativeAllChannelGoodCandidateRoster432(step:ActualOrdinaryHistoryStep)(cut:ℕ)
    (r:ActualOldNativeAllChannelInputRow432 N M):Finset (CC (RegisteredFace M.val)):=
  actualOldNativeGoodCarryCandidates432 step cut r.2
local notation "P0"=>actualOldNativeAllChannelGoodCandidateRoster432 step cut
local notation "AG0"=>actualOldNativeAllChannelGoodRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut sf sb frozenVec P0

theorem actualOldNativeAllChannelGoodCandidatesZero432
    (r:ActualOldNativeAllChannelInputRow432 N M)(c:CC (RegisteredFace M.val))
    (hc:c∉P0 r):
    (X r.1).M r.2 c=0:=by
  unfold actualOldNativeAllChannelCopiedInput432
  exact actualOldNativeGoodCarryCandidateZero432 _ _ _ _ _ _ _ _ _ _ _ hc

theorem actualOldNativeAllChannelGoodCandidateRowsf432
    (r:ActualOldNativeAllChannelInputRow432 N M)
    (ht:(gate r)=true→0<(X r.1).tc)
    (hgood:(gate r)=true→∀ c∈P0 r,chord ((X r.1).coarseGroup c.1)≤(X r.1).tc ∧
      (X r.1).eval.maskc c.1=true):
    (AG0).f r=(A).f r:=by
  apply actualOldNativeAllChannelGoodRowsf432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut sf sb frozenVec P0 r ht
  · intro _ c hc
    exact actualOldNativeAllChannelGoodCandidatesZero432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut r c hc
  · exact hgood

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelGoodCandidatesZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelGoodCandidateRowsf432
