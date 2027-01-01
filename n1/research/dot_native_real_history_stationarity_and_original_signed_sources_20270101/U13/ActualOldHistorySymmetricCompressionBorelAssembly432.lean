import ActualOldHistorySymmetricSameXExplicitWick432
import ActualOldHistorySymmetricPhysicalBandBorel432
import ActualOldPhysicalGroupedBorelOperations432
import ActualOldHistoryCorrectorJointCertificate432

/-! Actual nonempty-history same-X compression Borel assembly,
on ONE chart parameter z. The correction and resolvent are
assembled from actual original primitive families. Its raw/flat
path association is the genuine recursive lift iso from the
actual chart z0; this association is numerical-independent.
The certificate's fixed Path labels are proof indices only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Z:Type}[MeasurableSpace Z]
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X:Z→Paper.GaugeField N)(Ustar:Z→Paper.GaugeField M)
variable (hX:∀e,Measurable(fun z=>X z e))(hU:∀e,Measurable(fun z=>Ustar z e))
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
variable (wave contour:Z→ℂ)(hw:Measurable wave)(hc:Measurable contour)
variable (hGram:∀i j:ActualCellCompression s.L,Measurable (fun p:Fin 4→ℝ=>
  if p∈physicalMomentumBox then actualOldHistoryCellGram432 hs s (fun μ=>(p μ:ℂ)) i j else 0))
variable (z0:Z)

local notation "S0"=>actualOldHistoryCurrentSmoothBorel432 X hX s cutF rX 1 a z0
local notation "P0"=>actualOldHistorySymProjectionBorel432 X hX hs cutF rX 1 a η K z0
local notation "H0"=>actualOldHistorySymProjectionBorel432 Ustar hU (hs++[s]) cutC rC s.L a η K z0

def actualOldHistorySymBorelCurrentB432:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  (ActualOldFixedPathBorel432.constant ActualCountableColorPath.one).add
    (ActualOldFixedPathBorel432.stationaryC Gin P0)

local notation "B0"=>actualOldHistorySymBorelCurrentB432 hs X hX cutF η K a rX Gin z0
local notation "A0"=>actualOldHistoryCorrectorJointBorel432 X hX hs s cutF rX a contour hc hGram z0

def actualOldHistorySymBorelCurrentProduct432:ActualOldFixedPathBorel432 Z
    (SpinCompression N M) (SpinCompression N M) Read:=
  ActualOldFixedPathBorel432.compressionProduct S0 P0 B0 H0 wave contour hw hc A0

def actualOldHistorySymBorelFlatProduct432:ActualOldFixedPathBorel432 Z
    (SpinCompression N M) (SpinCompression N M) Read:=
  actualOldHistorySymBorelCurrentProduct432 hs s (fun _ _=>1) (fun _ _=>1)
    (fun _=>measurable_const) (fun _=>measurable_const) cutF cutC η K a rX rC
    (Gin.scale (fun _=>0) measurable_const) (fun _=>0) contour measurable_const hc hGram z0

/-- The literal numerical product evaluated at z, including
the current wave and same actual contour coefficient. -/
theorem actualOldHistorySymBorelCurrentProduct_bank432(z:Z):
    (actualOldHistorySymBorelCurrentProduct432 hs s X Ustar hX hU cutF cutC η K a rX rC Gin
      wave contour hw hc hGram z0).bank z=
      actualCompressionProductBank
        (actualOldHistoryCurrentS432 s (X z) cutF a rX)
        (actualOldHistorySymCurrentP0432 hs (X z) cutF η K a rX)
        (actualOldHistorySymCurrentB432 hs (X z) cutF η K a rX (Gin.bank z))
        (actualOldHistorySymCurrentH432 hs s (Ustar z) cutC η K a rC)
        (wave z) (contour z)
        (actualOldHistoryCellCorrectorBank432 hs s (contour z) (X z) cutF rX a):=by
  simp [actualOldHistorySymBorelCurrentProduct432,ActualOldFixedPathBorel432.compressionProduct,
    actualCompressionProductBank,actualOldHistorySymBorelCurrentB432,ActualOldFixedPathBorel432.stationaryC,
    actualOldHistorySymCurrentB432,actualColorStationaryC,actualOldHistoryCurrentS432,
    actualOldHistorySymCurrentP0432,actualOldHistorySymCurrentH432,actualOldHistorySymProjectionBorelBank432,
    actualOldHistoryCurrentSmoothBorel432,ActualOldFixedPathBorel432.bank,
    actualOldHistoryCorrectorJointBorelBank432]

local notation "Raw"=>actualOldHistorySymBorelCurrentProduct432 hs s X Ustar hX hU cutF cutC η K a rX rC
  Gin wave contour hw hc hGram z0
local notation "Flat"=>actualOldHistorySymBorelFlatProduct432 hs s cutF cutC η K a rX rC Gin contour hc hGram z0

/-- Fixed proof-label raw/flat association from the actual
structural iso at z0. No variation of coefficients can change
this association. The bank equality only casts the existing
actual path labels; it makes no numerical identification. -/
def actualOldHistorySymBorelCurrentProductShape432:
    ∀i j,(Raw).Path i j≃(Flat).Path i j:=by
  have hr:=actualOldHistorySymBorelCurrentProduct_bank432 hs s X Ustar hX hU cutF cutC η K a
    rX rC Gin wave contour hw hc hGram z0 z0
  have hf:=actualOldHistorySymBorelCurrentProduct_bank432 hs s (fun _ _=>1) (fun _ _=>1)
    (fun _=>measurable_const) (fun _=>measurable_const) cutF cutC η K a rX rC
    (Gin.scale (fun _=>0) measurable_const) (fun _=>0) contour measurable_const hc hGram z0 z0
  simp only [ActualOldFixedPathBorel432.scale_bank] at hf
  intro i j
  change (Raw.bank z0).Path i j≃(Flat.bank z0).Path i j
  rw [hr,show Flat.bank z0=_ from hf]
  exact (actualOldHistorySymPairedCompressionExplicitIso432 hs s (X z0) (Ustar z0)
    cutF cutC η K a rX rC (Gin.bank z0) (wave z0) (contour z0)).shape i j

/-- At the anchor, the induced fixed Path map preserves the
actual full lifted vector because the recursive physical iso
does. Numerical chart variation never changes either lift. -/
theorem actualOldHistorySymBorelCurrentProductShapeLift432
    (i j:SpinCompression N M)(p:(Raw).Path i j):
    (Raw).lift i j p=(Flat).lift i j
      (actualOldHistorySymBorelCurrentProductShape432 hs s X Ustar hX hU cutF cutC η K a rX rC
        Gin wave contour hw hc hGram z0 i j p):=by
  unfold actualOldHistorySymBorelCurrentProductShape432
  -- Transport the exact full bank equalities at z0 and their dependent labels.
  -- Their lift fields are by construction the fixed certificate lifts.
  generalize_proofs hr hf
  revert p
  cases hr
  cases hf
  intro p
  exact (actualOldHistorySymPairedCompressionExplicitIso432 hs s (X z0) (Ustar z0)
    cutF cutC η K a rX rC (Gin.bank z0) (wave z0) (contour z0)).sameLift i j p

/-- Direct fixed-label recurrence; the exact same-lift and
chartwise shape receipts are those of the explicit physical
iso, not an additional numerical constraint on the chart. -/
def actualOldHistorySymBorelCompressionResidual432
    (shape:∀i j,(Raw).Path i j≃(Flat).Path i j)
    (hLift:∀i j p,(Raw).lift i j p=(Flat).lift i j (shape i j p)):=
  ActualOldFixedPathBorel432.groupedCompression Raw Flat shape hLift s.L X hX rX a

def actualOldHistorySymBorelCompressionResolvent432
    (shape:∀i j,(Raw).Path i j≃(Flat).Path i j)
    (hLift:∀i j p,(Raw).lift i j p=(Flat).lift i j (shape i j p)):=
  ActualOldFixedPathBorel432.compressionInverse A0
    (actualOldHistorySymBorelCompressionResidual432 hs s X Ustar hX hU cutF cutC η K a rX rC Gin
      wave contour hw hc hGram z0 shape hLift)

theorem actualOldHistorySymBorelCompressionResolventCoeff432
    (shape:∀i j,(Raw).Path i j≃(Flat).Path i j)
    (hLift:∀i j p,(Raw).lift i j p=(Flat).lift i j (shape i j p))
    (i j:SpinCompression N M)
    (p:(actualOldHistorySymBorelCompressionResolvent432 hs s X Ustar hX hU cutF cutC η K a rX rC
      Gin wave contour hw hc hGram z0 shape hLift).Path i j)(b c:Fin 3):
    Measurable(fun z=>(actualOldHistorySymBorelCompressionResolvent432 hs s X Ustar hX hU
      cutF cutC η K a rX rC Gin wave contour hw hc hGram z0 shape hLift).coeff z i j p b c):=
  (actualOldHistorySymBorelCompressionResolvent432 hs s X Ustar hX hU cutF cutC η K a rX rC Gin
    wave contour hw hc hGram z0 shape hLift).measurableCoeff i j p b c

/-- Direct canonical certificate: the fixed association is
the exact original recursive raw/flat product shape. -/
def actualOldHistorySymBorelCanonicalResolvent432:=
  actualOldHistorySymBorelCompressionResolvent432 hs s X Ustar hX hU cutF cutC η K a rX rC
    Gin wave contour hw hc hGram z0
    (actualOldHistorySymBorelCurrentProductShape432 hs s X Ustar hX hU cutF cutC η K a rX rC
      Gin wave contour hw hc hGram z0)
    (actualOldHistorySymBorelCurrentProductShapeLift432 hs s X Ustar hX hU cutF cutC η K a rX rC
      Gin wave contour hw hc hGram z0)

end Step17Source.Occupied.Marked
