import ActualIntrinsicCanonicalSampleCarrierJan02
import ActualExplicitStationaryMeasuredChronologyJan02
import B7ActualOldResolvedWickSiteCommonExternalFiber432

/-! One fixed pre-sector reference countable label shape,
then exact finite keep transport to actual sampled/sector
bank. Gauge and numeric read values may differ; no equality
of the stationary numerical graph coefficients is asserted.
Source candidate, native coimport pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
noncomputable section
variable {N M:ℕ+}{Read:Type}

/-- Exactly the displayed countable grammar for the physical
Wick primitives, graph and logarithm contour. The two source
banks may have completely different numerical coefficients
and physical read lists. -/
structure ActualIntrinsicReferenceBankPathEqJan02
    (A B:OneSiteStepBank N M Read) where
  Pplus:∀i j,A.wick.Pplus.Path i j=B.wick.Pplus.Path i j
  J:∀i j,A.wick.J.Path i j=B.wick.J.Path i j
  Pminus:∀i j,A.wick.Pminus.Path i j=B.wick.Pminus.Path i j
  P:∀i j,A.wick.P.Path i j=B.wick.P.Path i j
  Pc:∀i j,A.wick.Pc.Path i j=B.wick.Pc.Path i j
  M0:∀i j,A.wick.M0.Path i j=B.wick.M0.Path i j
  Mc:∀i j,A.wick.Mc.Path i j=B.wick.Mc.Path i j
  Ep:∀i j,A.wick.Ep.Path i j=B.wick.Ep.Path i j
  Eh:∀i j,A.wick.Eh.Path i j=B.wick.Eh.Path i j
  graph:∀i j,A.graph.Path i j=B.graph.Path i j
  contour:∀i j,(A.contour.bank 0).Path i j=(B.contour.bank 0).Path i j

variable {J TagA TagB Pad:Type}
 [Fintype J][Nonempty J][DecidableEq J]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Pad][Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (Sref:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
local notation "S"=>actualIntrinsicCanonicalSampleCarrierJan02 Sref sample
variable (prior:ExplicitGraphState N)
variable (Uref Vref U V:Config N.val)(Wref W:Config M.val)
variable (assignedRef assigned:Finset (Link N.val))
variable (Fref F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
variable (rawR repairedR assignmentR colR incomingR:Link N.val→List Read)
variable (coarseR:Link M.val→List Read)
variable (raw repaired assignment col incoming:Link N.val→List Read)
variable (coarse:Link M.val→List Read)
variable (ω:ℂ)
local notation "BR"=>actualExplicitMeasuredMaskedBank Sref.template prior Uref Vref Wref
  assignedRef Fref d0 χ rawR repairedR assignmentR colR incomingR coarseR ω
local notation "BA"=>actualExplicitMeasuredMaskedBank S.template prior U V W
  assigned F d0 χ raw repaired assignment col incoming coarse ω

/-- Direct actual countable source grammar check. Incoming actual
graph state option is split because bare source has zero bank,
and generatedOut is always some with the same fixed spinCutC.
Field values, numerical stationary coefficients, selected mask
and read lists do not enter the displayed path constructors.
The dependent native coimport still needs replay; do not treat
this source-only rfl candidate as an already checked theorem. -/
def actualIntrinsicReferenceMeasuredBankPathEqJan02:
    ActualIntrinsicReferenceBankPathEqJan02 BR BA:=by
  cases prior <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    intro i j <;> rfl

section Keep
variable {A B:OneSiteStepBank N M Read}
variable (eq:ActualIntrinsicReferenceBankPathEqJan02 A B)
variable (K0:ActualOldWickSiteCommonKeep432 A.wick)

/-- Exact original spin-zero site source keep transported once
through each corresponding path grammar. No per-channel
selection, no numerical keep threshold. -/
def actualIntrinsicReferenceWickKeepJan02:ActualOldWickSiteCommonKeep432 B.wick where
  Pplus x y:=(K0.Pplus x y).map ((Equiv.cast (eq.Pplus _ _)).toEmbedding)
  J x y:=(K0.J x y).map ((Equiv.cast (eq.J _ _)).toEmbedding)
  Pminus x y:=(K0.Pminus x y).map ((Equiv.cast (eq.Pminus _ _)).toEmbedding)
  P x y:=(K0.P x y).map ((Equiv.cast (eq.P _ _)).toEmbedding)
  Pc x y:=(K0.Pc x y).map ((Equiv.cast (eq.Pc _ _)).toEmbedding)
  M0 x y:=(K0.M0 x y).map ((Equiv.cast (eq.M0 _ _)).toEmbedding)
  Mc x y:=(K0.Mc x y).map ((Equiv.cast (eq.Mc _ _)).toEmbedding)
  Ep x y:=(K0.Ep x y).map ((Equiv.cast (eq.Ep _ _)).toEmbedding)
  Eh x y:=(K0.Eh x y).map ((Equiv.cast (eq.Eh _ _)).toEmbedding)

def actualIntrinsicReferenceGraphKeepJan02
    (K:∀i j,Finset (A.graph.Path i j)):∀i j,Finset (B.graph.Path i j):=
  fun i j=>(K i j).map ((Equiv.cast (eq.graph i j)).toEmbedding)

def actualIntrinsicReferenceContourRootIsoJan02:
    ActualPhysicalContourRootKey A.contour≃ActualPhysicalContourRootKey B.contour:=
  Equiv.sigmaCongrRight (fun i=>Equiv.cast (eq.contour i i))

def actualIntrinsicReferenceContourKeepJan02
    (K:Finset (ActualPhysicalContourRootKey A.contour)):
    Finset (ActualPhysicalContourRootKey B.contour):=
  K.map (actualIntrinsicReferenceContourRootIsoJan02 eq).toEmbedding

end Keep
end
end Step17Source.Occupied.Marked
