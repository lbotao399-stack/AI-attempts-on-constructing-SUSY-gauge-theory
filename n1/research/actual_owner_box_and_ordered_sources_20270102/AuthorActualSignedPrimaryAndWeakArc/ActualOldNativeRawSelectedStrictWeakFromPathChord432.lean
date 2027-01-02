import ActualOldNativeRawBondPassFromPathChord432
import ActualOldNativeAllOrdersBasedChordFromLocalGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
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
variable (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)
local notation "Ug"=>actualOldLocalGaugeField432 g U
local notation "H"=>fun (y:Site M.val) (i:I)=>actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
  g y (rawSelectedFrame432 G U a y) i
local notation "rev"=>actualOldNativeRawReverseOrderEquiv432


/-- Same actual selected raw bond's three complete path banks imply
both the strict physical all-σ weak endpoint tests and true original
raw normalized predictor success. The same local gauge g is used
in all inequalities, not three independent weak frames. -/
theorem actualOldNativeRawSelectedStrictWeakFromPathChord432(hδQ:δQ≤1)
    (e:Link M.val)(ε εweak:ℝ)(hε:0≤ε)(hsmall:3*ε<1)(hpass:3*ε<δF)
    (hstrict:3*ε<εweak)(hBond:(25*ε)^2/2<δQ)
    (hpair:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,chord (rawPair432 G Ug y i j o)≤ε)
    (hroot:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,chord (rawRoot432 G Ug y i o)≤ε)
    (hline:∀j:TagB,chord (signedTransport Ug ((G).site e.1 ((G).sampleLeft e j)) (List.replicate step.L (.inl e.2)))≤ε):
    rawBondOK432 G U a e∧
    (∀σ:FrameOrder,∀i j:I,∀o:FrameOrder,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift σ) i j o)<εweak)∧
    (∀σ:FrameOrder,∀i j:I,∀o:FrameOrder,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift σ) i j o)<εweak):=by
  refine ⟨actualOldNativeOriginalRawBondPassFromPathChord432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a
    hδQ e ε hε hsmall hpass hpair hroot hline hBond,?_,?_⟩
  · intro σ i j o
    exact (actualOldNativeAllOrdersBasedChordFromPathChords432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      g U e.1 ε (hpair e.1 (by simp)) (hroot e.1 (by simp)) σ i j o).trans_lt hstrict
  · intro σ i j o
    exact (actualOldNativeAllOrdersBasedChordFromPathChords432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      g U (advance e.1 e.2) ε (hpair _ (by simp)) (hroot _ (by simp)) σ i j o).trans_lt hstrict
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedStrictWeakFromPathChord432
