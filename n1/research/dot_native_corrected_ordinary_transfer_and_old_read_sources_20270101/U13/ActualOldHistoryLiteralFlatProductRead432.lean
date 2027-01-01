import ActualOldHistoryLiteralWholeCompressionRead432

/-! Actual flat reference numerical source for the complete
same-X old cumulative product. Same stationary path labels
have zero coefficients without dropping any label. A true
recursive common shape square, explicitly registered below,
is the only relation required for grouped raw-flat equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)

def actualOldHistoryFlatStationaryAgreement432:
    ActualCountablePathReadAgreement432 (Gin.scale 0) (Gin'.scale 0) (fun _=>True) where
  shape:=hGin.shape
  sameLift:=hGin.sameLift
  sameReads:=hGin.sameReads
  sameWeight:=hGin.sameWeight
  coefficient i j p _:=by simp [ActualCountableColorPath.scale]

/-- Actual flat product at same ζ but zero wave, both true
fields identity and both complete incoming stationary banks
scaled zero. Full flat coefficient agreement holds without
any assumption on values of physical Gin or Gin'. -/
def actualOldHistoryLiteralFlatProductAgreement432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldHistoryPairedCompressionExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ).flat
      (actualOldHistoryPairedCompressionExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ).flat
      (fun _=>True):=
  actualOldHistoryLiteralRawProductAgreement432 hs s (fun _=>1) (fun _=>1)
    (fun _=>1) (fun _=>1) cutF cutC η K a rX rC (fun _ _=>rfl) (fun _ _=>rfl)
    (Gin.scale 0) (Gin'.scale 0) (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) 0 ζ

local notation "F" z ζ=>actualOldHistoryPairedCompressionExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ
local notation "F'" z ζ=>actualOldHistoryPairedCompressionExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ
local notation "hR" z ζ=>actualOldHistoryLiteralRawProductAgreement432 hs s X X' U U' cutF cutC η K a
  rX rC hx hu Gin Gin' hGin z ζ
local notation "hF" z ζ=>actualOldHistoryLiteralFlatProductAgreement432 hs s X X' U U' cutF cutC η K a
  rX rC Gin Gin' hGin z ζ

/-- The explicit pairing shape is the structural map determined
by the original constructor at each side. This square says
both paths select the same actual flat label; no whole-matrix
or numerical equality is assumed. It is the structural
constructor induction of the companion mathematical note. -/
theorem actualOldHistoryLiteralFlatProductCoefficient432(z ζ:ℂ)
    (hSquare:∀i j p,(hF z ζ).shape i j ((F z ζ).shape i j p)=
      (F' z ζ).shape i j ((hR z ζ).shape i j p)):
    ∀i j p,(F z ζ).flat.coeff i j ((F z ζ).shape i j p)=
      (F' z ζ).flat.coeff i j ((F' z ζ).shape i j ((hR z ζ).shape i j p)):=by
  intro i j p
  rw [←hSquare]
  exact (hF z ζ).coefficient i j ((F z ζ).shape i j p) (fun _ _=>trivial)

def actualOldHistoryLiteralResidualFromFlatSquare432(z ζ:ℂ)
    (hSquare:∀i j p,(hF z ζ).shape i j ((F z ζ).shape i j p)=
      (F' z ζ).shape i j ((hR z ζ).shape i j p)):
    ActualCountablePathReadAgreement432
      (actualOldHistoryCompressionResidualExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOldHistoryCompressionResidualExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree:=
  actualOldHistoryLiteralResidualAgreement432 hs s X X' U U' cutF cutC η K a rX rC
    hx hu Gin Gin' hGin z ζ
    (actualOldHistoryLiteralFlatProductCoefficient432 hs s X X' U U' cutF cutC η K a
      rX rC hx hu Gin Gin' hGin z ζ hSquare)

end Step17Source.Occupied.Marked
