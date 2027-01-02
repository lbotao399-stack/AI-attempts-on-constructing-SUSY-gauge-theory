import ActualOldNativeAnnularPhysicalInsertionChord432
import ActualOldNativeRawSelectedStrictWeakFromPathChord432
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


/-- Same actual held fine insertion along [0,1] stays on both
original successful endpoint and bond branches, from the complete
genuine base read bank and a small full fine direction. The local
gauge is fixed once on that actual protected patch. All three
physical read families and each signed occurrence are retained.
K is an original actual path-length cap, allowed fixed-stage L. -/
theorem actualOldNativeAnnularRawStrictWeakArcFromBaseReads432(hδQ:δQ≤1)
    (w:ActualFrameInput N.val)(e:Link M.val)(K:ℕ)(δ εweak:ℝ)(hδ:0≤δ)
    (hP:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hR:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)(hL:step.L≤K)
    (hPRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),chord ((Ug) f)≤δ)
    (hRRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),chord ((Ug) f)≤δ)
    (hSRead:∀j:TagB,∀f∈actualRouteReads ((G).site e.1 ((G).sampleLeft e j))
      (List.replicate step.L (.inl e.2)),chord ((Ug) f)≤δ)
    (hsmall:3*(K:ℝ)*(δ+2*‖w‖)<1)(hpass:3*(K:ℝ)*(δ+2*‖w‖)<δF)
    (hstrict:3*(K:ℝ)*(δ+2*‖w‖)<εweak)
    (hBond:(25*(K:ℝ)*(δ+2*‖w‖))^2/2<δQ):
    ∀s∈Set.Icc (0:ℝ) 1,
      let V:=actualOldPhysicalInsertedField432 U (s•w)
      rawBondOK432 G V a e∧
      (∀σ:FrameOrder,∀i j:I,∀o:FrameOrder,chord (actualOldOrderedCompactBasedPair432 V
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift σ) i j o)<εweak)∧
      (∀σ:FrameOrder,∀i j:I,∀o:FrameOrder,chord (actualOldOrderedCompactBasedPair432 V
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift σ) i j o)<εweak):=by
  intro s hs V
  let α:=δ+2*‖w‖
  let ε:ℝ:=(K:ℝ)*α
  have hα:0≤α:=by positivity
  have hε:0≤ε:=by positivity
  have hpair:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,
      chord (rawPair432 G (actualOldLocalGaugeField432 g V) y i j o)≤ε:=by
    intro y hy i j o
    unfold rawPair432
    refine (actualOldNativeAnnularGaugePathChord432 g U w s hs _ _ δ hδ (hPRead y hy i j o)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP i j o) hα
  have hroot:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,
      chord (rawRoot432 G (actualOldLocalGaugeField432 g V) y i o)≤ε:=by
    intro y hy i o
    unfold rawRoot432
    refine (actualOldNativeAnnularGaugePathChord432 g U w s hs _ _ δ hδ (hRRead y hy i o)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR i o) hα
  have hline:∀j:TagB,chord (signedTransport (actualOldLocalGaugeField432 g V)
      ((G).site e.1 ((G).sampleLeft e j)) (List.replicate step.L (.inl e.2)))≤ε:=by
    intro j
    refine (actualOldNativeAnnularGaugePathChord432 g U w s hs _ _ δ hδ (hSRead j)).trans ?_
    exact mul_le_mul_of_nonneg_right (by simpa using (show (step.L:ℝ)≤K by exact_mod_cast hL)) hα
  exact actualOldNativeRawSelectedStrictWeakFromPathChord432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn g V a hδQ e ε εweak hε
    (by simpa only [ε,α,mul_assoc] using hsmall)
    (by simpa only [ε,α,mul_assoc] using hpass)
    (by simpa only [ε,α,mul_assoc] using hstrict)
    (by simpa only [ε,α,mul_assoc] using hBond)
    hpair hroot hline
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawStrictWeakArcFromBaseReads432
