import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeScheduledRegisteredRawOffset432
import ActualOldNativeSelectedPhysicalFloorFromGatedIdentityRows432
import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativePhysicalRowReadSupport432
import ActualOldBareHistoryDefinitionCore432
import ActualOldRegisteredOrdinaryInputCoreUnified432

/-! Native literal formula of the original old copied-field all-channel
affine producer. Same old corrected history, same registeredOrdinaryInput,
same Ubar, one weight √(1/384), actual physical signed column pull, original
right-trivial DQ, original pulled offset and frozen coordinate fold.
The signed geometry per h is an explicit original registration input.
The exact old Paper source-coimport/reindex remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1ScheduledAllChannelRawOffsetN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ScheduledAllChannelRawOffsetM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1ScheduledAllChannelRawOffsetNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D0:ℝ)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin D0
local notation "η"=>actualOldNativeScheduledFiveRate432 J step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D0)
local notation "Ggeom"=>actualOldNativeLiftGeom432 η
local notation "Hgeom"=>actualOldNativeLiftGeom432 (η/2)
local notation "WCap"=> (3*(Fintype.card HistTwo:ℝ)*Kec)*Hgeom
local notation "BCap"=>Real.sqrt (row).cdout+WCap
local notation "EF"=>actualOldNativeFineEllCap432 η Ke
def actualOldNativeScheduledAllChannelRawOffsetPrice432(t A:ℝ):ℝ:=
  Real.sqrt (1/384:ℝ)*
    (|2*(Real.sqrt (row).cdfine+EF)+(36*Kf*Ggeom*BCap*A)*t/(step.L:ℝ)^2|+
     |2*Real.sqrt step.κ+(36*Kn*Ggeom*BCap*A)*t|)
theorem actualOldNativeScheduledAllChannelRawOffset432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (ht:0≤v.tc)(hr:0<v.rsel)(hσ:v.rsel⁻¹≤η/2)
    (t A:ℝ)(ht0:0≤t)(hA0:0≤A)(htc:v.tc≤A*t)
    (rr:ActualOldNativeAllChannelInputRow432 N M):
    |actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v V cut rr|≤actualOldNativeScheduledAllChannelRawOffsetPrice432 (step:=step) J κmin D0 t A:=by
  have hp:=actualOldNativeScheduledRegisteredRawOffset432 J steps step κmin D0 hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hNM
    v (Us rr.1) (Us rr.1) (actualOldNativeAffineSignedField432 V rr.1)
    (actualOldNativeAffineSignedField432 Qbar rr.1) cut ht hr hσ t A ht0 hA0 htc
  unfold actualOldNativeAllChannelRawOffset432 actualOldNativeScheduledAllChannelRawOffsetPrice432
  dsimp only [actualOldNativeAllChannelCopiedInput432]
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  cases h:rr.2 with
  | inl f=>
    simp only [h]
    exact (hp.1 f).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  | inr e=>
    simp only [h]
    exact (hp.2 e).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledAllChannelRawOffset432






