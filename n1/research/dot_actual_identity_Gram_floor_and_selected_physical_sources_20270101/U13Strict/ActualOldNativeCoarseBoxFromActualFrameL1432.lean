import ActualOldNativeStraightPatchIncidence432
import ActualOldNativeCoarseBoxRoster432

/-! Actual original (10.4) mean/sample branch: the prescribed
common frame weighted connector L1 gives a bound for the same raw
chosen predictor. Both min and sampled branches, no small-field
assumption and no reselecting an independent minimizer. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualRepairPathCompatibility851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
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



variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W:Config M.val)(cut:ℕ)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ1:δQ<1)
local notation "Q"=>rawPredictor432 G U a b hδ1.le
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q cut
local notation "C"=>RegisteredFace M.val

/-- Caller supplies only actual common-frame full endpoint and straight
read prices in the physical Box, same chosen predictor used in X.
The L^-2 factor and four stored noise reads follow exactly. -/
theorem actualOldNativeCoarseBoxFromActualFrameL1432
    (hJ:0<step.J)(hδ:0<δQ)(hm:1<M.val)(R:ℕ)(Kf Kg:ℝ)(hKf:0≤Kf)(hKg:0≤Kg)
    (hSite:∀y,Function.Injective ((G).site y))
    (hMem:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (g:C→Site N.val→SU2)(c:C→Site M.val→SU2)
    (hFrame:∀q:C,∀i:Fin 4,let e:=actualOldNativeCoarseBoundaryRead432 q i
      ∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),
        (∑j:I,chord (((c q y)⁻¹)*rawSelectedFrame432 G U a y j*((g q ((G).site y j))⁻¹)))≤
          Kf*(step.L:ℝ)^2*(∑p∈actualOldNativeRegisteredFineBox432 step.L R q,chord ((X).fineGroup p)))
    (hStraight:∀q:C,∀i:Fin 4,let e:=actualOldNativeCoarseBoundaryRead432 q i
      (∑f∈actualOldNativeStraightReadSet432 ((G).site e.1) step.L e.2,
        chord (actualOldLocalGaugeField432 (g q) U f))≤
          Kg*(step.L:ℝ)*(∑p∈actualOldNativeRegisteredFineBox432 step.L R q,chord ((X).fineGroup p))):
    ∀q:C,chord ((X).coarseGroup q)≤
      (∑p∈actualOldNativeRegisteredFineBox432 step.L R q,
        (4*(2/δQ)*(2*Kf+Kg)*((step.L:ℝ)^2)⁻¹)*chord ((X).fineGroup p))+
      ∑e∈actualOldNativeCoarseBoundarySet432 q,chord ((X).noiseGroup e):=by
  classical
  intro q
  let PS:=∑p∈actualOldNativeRegisteredFineBox432 step.L R q,chord ((X).fineGroup p)
  let P:=4*(2/δQ)*(2*Kf+Kg)*((step.L:ℝ)^2)⁻¹*PS
  have hp:∀i:Fin 4,let e:=actualOldNativeCoarseBoundaryRead432 q i
      chord (((c q e.1)⁻¹)*Q e*c q (advance e.1 e.2))≤P/4:=by
    intro i
    let e:=actualOldNativeCoarseBoundaryRead432 q i
    have h1:=hFrame q i e.1 (by change e.1∈({e.1,advance e.1 e.2}:Finset (Site M.val));simp)
    have h2:=hFrame q i (advance e.1 e.2) (by change advance e.1 e.2∈({e.1,advance e.1 e.2}:Finset (Site M.val));simp)
    have h3:∑j:I,chord (signedTransport (actualOldLocalGaugeField432 (g q) U) ((G).site e.1 j)
      (List.replicate step.L (.inl e.2)))≤Kg*(step.L:ℝ)^2*PS:=by
      have h0:=actualOldNativeStraightPatchChordIncidence432 (actualOldLocalGaugeField432 (g q) U)
        ((G).site e.1) (hSite e.1) step.L e.2
      have hh:=h0.trans (mul_le_mul_of_nonneg_left (hStraight q i) (by positivity))
      exact hh.trans_eq (by ring)
    have hq:=actualOldNativeRawSelectedPredictorFromL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      U a b (g q) (c q) e hJ hδ hδ1 (hMem e)
      (Kf*(step.L:ℝ)^2*PS) (Kf*(step.L:ℝ)^2*PS) (Kg*(step.L:ℝ)^2*PS) h1 h2 h3
    refine hq.trans_eq ?_
    dsimp [P]
    have hL: (step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
    field_simp [hL,hδ.ne']
    ring
  have hq:=actualOldNativeCoarseBoundaryComparison432 W Q q (c q) P hp
  change chord ((X).coarseGroup q)≤_ 
  change chord ((X).coarseGroup q)≤_ at hq
  have hsum:=actualOldNativeCoarseBoundarySetSum432 hm q (fun e=>chord (W e*(Q e)⁻¹))
  rw [hsum] at hq
  exact hq.trans_eq (by dsimp [P,PS];rw [Finset.mul_sum];rfl)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoxFromActualFrameL1432
