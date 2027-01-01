import ActualOldNativeScheduledRawMismatchContour432
import ActualOldNativeScheduledCenteredDefectFromPhysicalRead432
import ActualOldNativeInputPiecewiseSixCarry432
noncomputable section
set_option maxHeartbeats 4000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
open MeasureTheory
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I) (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W:Config M.val)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (R r:ℕ)(Fweak:Finset (Link N.val))(Cweak:Finset (Link M.val))
variable (δ:ℝ)(K:ℕ)
local notation "row" => actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
local notation "S" => actualOldDiagonalHistory432 steps
local notation "Q" => rawPredictor432 G U a b hδQ
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "η" => actualOldNativeScheduledFiveRate432 J step.J κmin D
local notation "Kf" => actualOldNativeScheduledMfCap432 J step.J κmin D
local notation "Kn" => actualOldNativeScheduledMnCap432 J step.J κmin D
local notation "Ke" => actualOldHistUniformEllCap432 J κmin row
local notation "Kc" => actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D)
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "EF" => actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdfine row) η Ke δ (step.L*r)
local notation "EN" => actualOldNativeE1NoiseLocalCap432 step.κ δ K
local notation "EC" => actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdout row) η Kc δ r
local notation "E0" => actualOldNativeE1GlobalCap432 step row η Ke δ K
local notation "C0" => actualOldNativeMColCap432 step.L η Kf Kn
local notation "D0" => actualOldNativeMColDiffCap432 step.L (step.L*r) r η Kf Kn δ
local notation "Kcomp" => actualOldNativeScheduledNCap432 J step.J κmin D
local notation "Geom" => actualOldNativeLiftGeom432 η
local notation "HalfGeom" => actualOldNativeLiftGeom432 (η/2)
local notation "gWeak" => Geom*HalfGeom*(5184*Kf^2+1728*Kn^2+6912*Kcomp^2)*(2/η+2)*δ*step.L
  +Geom*HalfGeom*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Kcomp^2)*Real.exp (-(η/2)*(r:ℝ))
local notation "rWeak" => D0*E0+C0*(EF+EN)+EC

/-! Both exact native price sources use the SAME literal actual selected
history, shared root table T, raw tagged Q and copied/held fields.
Only the local physical weak read roster is restricted to the weak set;
the complement keeps arbitrary (proved) rough prices. -/
theorem actualOldNativeScheduledRawSixCarryPiecewise432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀i:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (hδ:0≤δ)(hrf:step.L*r≤R)(hrc:r≤R/step.L)
    (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hLK:step.L≤K)(rev:FrameOrder≃FrameOrder)
    (hrev:∀y:Site M.val,∀i j o,rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀y:Site M.val,∀i o,rawPair432 G U y i i o=1)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hMember:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hc:0≤(X).cdc)(ht:0≤(X).tc)(hcb:(X).cdc≤2*(X).bc)
    (weak:Finset C)(gR ν:C→ℝ)(rR:CC C→ℝ)
    (hgR:∀q,0≤gR q)(hν:∀q,0<ν q)
    (hGWeak:∀q:CC C,q.1∈weak→ActualOldDefectLocalPhysicalRead432 steps step row v U Ubar W Q R (step.L*r) r δ q)
    (hRWeak:∀q:CC C,q.1∈weak→ActualOldNativeMismatchReadReceipts432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      J steps κmin D v U Ubar W a b hδQ R (step.L*r) r Fweak Cweak δ q)
    (hGRough:∀q:CC C,q.1∉weak→(∑j:CC C,|defectMatrix (X).eval q j|)≤gR q.1)
    (hRRough:∀q:CC C,q.1∉weak→|((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|≤rR q):
    let g:C→ℝ:=fun q=>if q∈weak then gWeak else gR q
    let e:CC C→ℝ:=fun q=>if q.1∈weak then rWeak else rR q
    |(∑q:C,mismatchEnergy (X).eval q)+(∑q:C,defectEnergy (X).eval q)|
      ≤ (∑q:C,(g q+ν q)*coarseBase (X).eval q)+(∑i:CC C,e i^2/ν i.1)/2 := by
  dsimp only
  have A:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have hGpos:0≤gWeak:=by
    have hη:=A.ηpos
    unfold actualOldNativeLiftGeom432
    positivity
  have hG:∀q:CC C,q.1∈weak→(∑j:CC C,|defectMatrix (X).eval q j|)≤gWeak := by
    intro q hq
    exact actualOldNativeScheduledCenteredDefectFromPhysicalRead432 J steps step κmin D
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hNM
      v U Ubar W Q R r hrf hrc q δ hδ (hGWeak q hq)
  have hR:∀q:CC C,q.1∈weak→|((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|≤rWeak := by
    intro q hq
    exact actualOldNativeScheduledRawMismatchContour432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      J steps κmin D v U Ubar W a b hδQ R (step.L*r) r Fweak Cweak δ K
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hδ hrf hrc
      hsmall hpassF hpassQ hLK rev hrev hself hPLen hRLen hMember q (hRWeak q hq)
  exact actualOldNativeInputPiecewiseSixCarry432 (X) hc ht hcb weak
    (fun _=>gWeak) gR ν (fun _=>rWeak) rR (fun _=>hGpos) hgR hν hG hGRough hR hRRough

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRawSixCarryPiecewise432
