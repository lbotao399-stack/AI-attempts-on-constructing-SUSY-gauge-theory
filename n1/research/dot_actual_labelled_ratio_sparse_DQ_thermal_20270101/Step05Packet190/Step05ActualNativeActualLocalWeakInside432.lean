import Step05ActualNativeUniformIBorelLocalBranch432
import Step05ActualNativeUniformIWeakRadiusInside432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn


/-! At any genuinely weak physical U0, choose IFT at its ACTUAL
same Borel bank/log (not a fixed-I radius about flat). Uniform H0
chart injectivity compares every nearby actual Borel log to this
local smooth ψ. The needed weak radius is entirely cardinal-uniform;
only the open differentiability neighborhood may depend on U0. -/
include axialDecode member decode δF δQ Cn in
/-! Choose an actual W weak radius before I/L satisfying any genuine
local derivative cap radius r; exact same actual local Borel ψ and
original Y stationary germ, not a fitted frame. -/
theorem rawTopNativeActualLocalWeakInside432(r:ℝ)(hr:0<r)(hδ:0<δF)
    (hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    let ε:=Classical.choose (rawTopNativeActualWeakRadiusInside432
      (min r actualOldNativeUniformRho432) δF (lt_min hr actualOldNativeUniformThresholdSpec432.1) hδ)
    0<ε∧∀(y:Site M.val)(U0:Config N.val),
      (∀ᶠ U in 𝓝 U0,∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤ε)→
      ∃ψ:Bank→Z,
        ‖actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0-actualOldBasedFlatBank432‖<r∧
        ‖ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0)‖<r∧
        ContDiffAt ℝ ⊤ ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0)∧
        (∀ᶠ A in 𝓝 (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0),actualOldBasedFrameY432 A (ψ A)=0)∧
        (∀ᶠ U in 𝓝 U0,ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U)=actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y∧rawSiteOK432 G U y):=by
  intro ε
  let ρ:=actualOldNativeUniformRho432
  have hρ:0<ρ:=actualOldNativeUniformThresholdSpec432.1
  have hH:=actualOldNativeUniformThresholdSpec432.2.2.2
  obtain ⟨hε,hεδ,hεu,her,hlogr⟩:=Classical.choose_spec (rawTopNativeActualWeakRadiusInside432 (min r ρ) δF (lt_min hr hρ) hδ)
  refine ⟨hε,?_⟩
  intro y U0 hNear
  have hd:=rawTopNativeActualWeakBorelData432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y U0 ε hε.le hεδ hεu hsmall hNear.self_of_nhds
  obtain ⟨ψ,h0,hs,he,hSame⟩:=rawTopNativeActualUniformIBorelLocalBranch432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y U0 ε ρ
    hε hεδ hεu hsmall (her.trans_le (min_le_right _ _)) (hlogr.trans_le (min_le_right _ _)) (hH I) hNear
  refine ⟨ψ,hd.1.trans_lt (her.trans_le (min_le_left _ _)),?_,hs,he,hSame⟩
  rw [h0]
  exact hd.2.1.trans_lt (hlogr.trans_le (min_le_left _ _))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualLocalWeakInside432
