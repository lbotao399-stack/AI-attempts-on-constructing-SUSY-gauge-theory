import B7ActualOldSelectedStationaryGeometryReceipt432
import ActualOldEffectiveComplexBondRoster432
import B7ActualVariableOrdinaryHistoryFreeBandsCompressionEnds432

/-! Actual original old (11.3) extracted flat gauge scalar and
zero-wave occupied scalar on the SAME measured stage and tree.
No arbitrary Ahat input: reproduce actual empty-seed copied
identity selected rows from same physical patch geometry, zero
flat minimizing roots. Corrected T implementation is required by
imported old full rows; flat Gram itself uses only direct L.
Native replay separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked.VariableHistory
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameCompletedProjector851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read I J:Type}
  [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)

namespace ActualOldOrdinarySharedReferenceTable432

def flatSites432 (h:H):ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I):=
  {T.sites h with z:=fun _=>0}

/-- Actual same geometry on identity copied input, with actual
flat zero frame. The genuine flat stationary equation (zero
derivative of original trace cost at identity) is supplied as
a proof on THIS actual table, not another fitted z. -/
def flatTable432
    (hY:∀h:H,∀y:Site M.val,
      actualFrameY (actualOldOrdinarySignedCopyNative432 step cutF (fun _=>1) h)
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM y)
          (T.flatSites432 h).lift ((T.flatSites432 h).order y)) 0
          ((T.flatSites432 h).z y)=0):
    ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF (fun _=>1) where
  sites:=T.flatSites432
  stationary:=hY

end ActualOldOrdinarySharedReferenceTable432

def actualOldEmptySeedSites432 (_:Empty):Finset (NativeSite M.val):=∅

variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)

/-- The literal same actual frame geometry and physical tree of
the selected state, rebuilt flat with empty seeds, all original
own midpoint windows. The row source is the original physical
old all-H selected affine bank at identity; no externally
supplied determinant. Genuine flat hY/mean nonzero hold on the
original exact flat branch. -/
def actualOldMeasuredFlatGram432
    (T0:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF (fun _=>1))
    (v:ActualPhysicalRowScalars)
    (hnz0:∀b:Link M.val,actualAvg (T0.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):
    Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ:=
  let C:=S.source.measured.template.common
  let tree:=actualOldMeasuredPhysicalTree432 S
  let sites:Empty→Finset (NativeSite M.val):=actualOldEmptySeedSites432
  let rows:=actualOldOrdinarySelectedRowsOnPhysicalChart432 T0 C.gaugeHs C.row
    v C.cutC hnz0 cut sites r tree (fun _=>1) dchart cfrozen χfrozen
  fullSelectedGram (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r tree) rows

/-- Actual non-tree POSITIVE BOND count, not color coordinate
count (color dimension enters the Haar/Gaussian factor separately).
On the true admitted per-cell trees this is 3*N^4+M^4. -/
def actualOldMeasuredNonTreeCount432:ℕ:=by
  classical
  exact (Finset.univ.filter fun e:Link N.val=>actualOldMeasuredPhysicalTree432 S e=false).card

/-- Probability Haar density at identity in original iPauli
logarithmic coordinates. Mathematical normalized SU2/S³ proof
and native Haar convention supplied in accompanying note. -/
def actualOldNativeHaarOrigin432:ℝ:=1/(2*Real.pi^2)

/-- Physical extracted Gaussian-Haar factor at actual complex
inverse coupling β, using the analytic branch continued from
positive real β. On the original right-half-plane strip, 2π/β
has positive real part. This is not the comparison scale y. -/
def actualOldFlatHaarGaussian432 (β:ℂ):ℂ:=
  (actualOldNativeHaarOrigin432:ℂ)*
    Complex.exp ((3/2:ℂ)*Complex.log ((2*Real.pi:ℂ)/β))

/-- Original (11.3) multiplicative scalar. uIn is TOTAL incoming
physical logarithm, never multiplied by fine volume again.
Use the exact effective κβ bond factor on every actual coarse
positive bond once. The real Gram determinant must be positive
on the certified original flat gap; not a totalized proof. -/
def actualOldGaugeFlatScalar432
    (uIn β:ℂ)
    (T0:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF (fun _=>1))
    (v:ActualPhysicalRowScalars)
    (hnz0:∀b:Link M.val,actualAvg (T0.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):ℂ:=
  let C:=S.source.measured.template.common
  let Ahat:=actualOldMeasuredFlatGram432 S T0 v hnz0 cut r dchart cfrozen χfrozen
  Complex.exp uIn *
    (XuGap.actualOldComplexBondZ432 ((C.gaugeStep.κ:ℂ)*β)^(Fintype.card (Link M.val)))⁻¹ *
    (actualOldFlatHaarGaussian432 β)^(actualOldMeasuredNonTreeCount432 S) *
    ((Real.sqrt Ahat.det:ℝ):ℂ)⁻¹

/-- Literal physical signed coarse momentum mesh. ap is the actual
physical spin character (all four true for the U19 sector).
It must match the source's spin signs; not an independently
selected boundary convention. -/
def actualOldPhysicalMomentum432 (ap:Fin 4→Bool)(k:Fin 4→Fin M.val):HistMomentum:=
  fun μ=>(2*Real.pi:ℂ)*
    ((k μ).val+(if ap μ then (1/2:ℂ) else 0))/(M.val:ℂ)

/-- Exact finite zero-wave occupied compression log. Gram is
spin-only; full physical color identity contributes multiplicity
three, and positive paired λ is square root of full determinant.
Uses current step and same prior ordinary variable gauge list in
reverse coarse-to-fine order, no hard-two insertion. Actual free
positive Gram/all-alias Fourier receipt separately required. -/
def actualOldFlatOccupiedLog432 (ap:Fin 4→Bool):ℝ:=
  let C:=S.source.measured.template.common
  (3/2:ℝ)*∑k:Fin 4→Fin M.val,
    Real.log ((actualHistoryCellGram C.gaugeStep C.gaugeHs.reverse
      (actualOldPhysicalMomentum432 ap k)).det).re

/-- Same original combined flat reference scalar, λ_0 once.
Trial wave residual and every later scalar correction/normalization
remain in their original own ledger. This is not full u_out. -/
def actualOldGaugeOccupiedFlatScalar432
    (uIn β:ℂ)(ap:Fin 4→Bool)
    (T0:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF (fun _=>1))
    (v:ActualPhysicalRowScalars)
    (hnz0:∀b:Link M.val,actualAvg (T0.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):ℂ:=
  actualOldGaugeFlatScalar432 S uIn β T0 v hnz0 cut r dchart cfrozen χfrozen *
    Complex.exp (actualOldFlatOccupiedLog432 (M:=M) S ap)

/-- Same selected table, not an independent flat chart. Rebuild
T0 by zeroing only its nonflat stationary coordinate values,
retain the actual geometry/order labels and same physical tree.
The actual flat stationary and mean nonzero proofs concern
THIS resulting table. -/
def actualOldSameTableGaugeOccupiedFlatScalar432
    (V:Config M.val)
    (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF V)
    (hY:∀h:H,∀y:Site M.val,
      actualFrameY
        (actualOldOrdinarySignedCopyNative432 S.source.measured.template.common.gaugeStep
          S.source.measured.template.common.cutF (fun _=>1) h)
        (actualOrderedFrameTable
          (fineCenter S.source.measured.template.common.gaugeStep.L
            S.source.measured.template.common.gaugeStep.hL
            S.source.measured.template.common.hNM y)
          (T.flatSites432 h).lift ((T.flatSites432 h).order y)) 0
          ((T.flatSites432 h).z y)=0)
    (hnz0:∀b:Link M.val,actualAvg ((T.flatTable432 hY).connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (uIn β:ℂ)(ap:Fin 4→Bool)(v:ActualPhysicalRowScalars)
    (cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):ℂ:=
  actualOldGaugeOccupiedFlatScalar432 S uIn β ap (T.flatTable432 hY)
    v hnz0 cut r dchart cfrozen χfrozen

end Step17Source.Occupied.Marked
