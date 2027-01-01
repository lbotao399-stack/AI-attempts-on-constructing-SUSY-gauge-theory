import ActualOldNativeAllChannelCopiedAffineRows432
import ActualSelectedGoodCarryCurveInputRebound432

/-! The original selected physical affine rows, extended on the good carry branch only. No raw clamp differentiability at the threshold. -/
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
  (P:ActualOldNativeAllChannelInputRow432 N M→Finset (CC (RegisteredFace M.val)))
local notation "A"=>actualOldNativeAllChannelSelectedAffineRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut sf sb frozenVec
local notation "gate" r=> (match r.2 with | .inl (f,_,_)=>sf r.1 f | .inr (e,_)=>sb r.1 e)

def actualOldNativeAllChannelGoodOffset432(r:ActualOldNativeAllChannelInputRow432 N M):ℝ:=
  Real.sqrt (1/384:ℝ) * match r.2 with
  | .inl f=>(X r.1).eval.fine f-actualGoodPull (X r.1) (.inl f) (P r)
  | .inr e=>(X r.1).eval.noise e-actualGoodPull (X r.1) (.inr e) (P r)

def actualOldNativeAllChannelGoodRows432:
    XuGap.Sprint19.Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M) where
  L := (A).L
  f r := if (gate r) then
    actualOldNativeAllChannelGoodOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut P r +
      ∑ q,actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut r q*frozenVec q
    else 0

local notation "AG"=>actualOldNativeAllChannelGoodRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut sf sb frozenVec P

theorem actualOldNativeAllChannelGoodOffset_eq432
    (r:ActualOldNativeAllChannelInputRow432 N M)
    (ht:0<(X r.1).tc)
    (hzero:∀ c,c∉P r→(X r.1).M r.2 c=0)
    (hgood:∀ c∈P r,chord ((X r.1).coarseGroup c.1)≤(X r.1).tc ∧
      (X r.1).eval.maskc c.1=true):
    actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut r =
      actualOldNativeAllChannelGoodOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut P r :=by
  have hh:=actualPull_good_eq (X r.1) r.2 (P r) ht hzero hgood
  rcases r with ⟨h,f|e⟩
  · simpa only [actualOldNativeAllChannelRawOffset432,actualOldNativeAllChannelGoodOffset432] using
      congrArg (fun y=>Real.sqrt (1/384:ℝ)*((X h).eval.fine f-y)) hh
  · simpa only [actualOldNativeAllChannelRawOffset432,actualOldNativeAllChannelGoodOffset432] using
      congrArg (fun y=>Real.sqrt (1/384:ℝ)*((X h).eval.noise e-y)) hh

theorem actualOldNativeAllChannelGoodRowsL432
    (r:ActualOldNativeAllChannelInputRow432 N M)(q:ActualOldDirectCol432 N):
    (AG).L r q=(A).L r q:=rfl

theorem actualOldNativeAllChannelGoodRowsf432
    (r:ActualOldNativeAllChannelInputRow432 N M)
    (ht:(gate r)=true→0<(X r.1).tc)
    (hzero:(gate r)=true→∀ c,c∉P r→(X r.1).M r.2 c=0)
    (hgood:(gate r)=true→∀ c∈P r,chord ((X r.1).coarseGroup c.1)≤(X r.1).tc ∧
      (X r.1).eval.maskc c.1=true):
    (AG).f r=(A).f r:=by
  let S:=∑ q,actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut r q*frozenVec q
  change (if (gate r)=true then actualOldNativeAllChannelGoodOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut P r+S else 0)=
    (if (gate r)=true then actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut r+S else 0)
  by_cases hg:(gate r)=true
  · rw [if_pos hg,if_pos hg,actualOldNativeAllChannelGoodOffset_eq432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut P r (ht hg) (hzero hg) (hgood hg)]
  · rw [if_neg hg,if_neg hg]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelGoodOffset_eq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelGoodRowsL432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelGoodRowsf432
