import ActualOldHistoryLiteralCurrentProductSquare432

/-! Exact actual flat coefficient receipt on genuine chart
read maps and true original structural raw/flat association.
No separate caller hflat or arbitrary numerical signed sum. -/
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
local notation "F" z ζ=>actualOldHistoryPairedCompressionExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ
local notation "F'" z ζ=>actualOldHistoryPairedCompressionExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ
local notation "hR" z ζ=>actualOldHistoryLiteralRawProductAgreement432 hs s X X' U U' cutF cutC η K a
  rX rC hx hu Gin Gin' hGin z ζ
local notation "hF" z ζ=>actualOldHistoryLiteralFlatProductAgreement432 hs s X X' U U' cutF cutC η K a
  rX rC Gin Gin' hGin z ζ

theorem actualOldHistoryLiteralProductSquareNative432(z ζ:ℂ):
    ∀i j p,(hF z ζ).shape i j ((F z ζ).shape i j p)=
      (F' z ζ).shape i j ((hR z ζ).shape i j p):=by
  intro i j p
  change (hF z ζ).liftIso.shape i j ((F z ζ).shape i j p)=
    (F' z ζ).shape i j ((hR z ζ).liftIso.shape i j p)
  rw [actualOldHistoryLiteralRawProductReadIso432,actualOldHistoryLiteralFlatProductReadIso432]
  exact actualOldHistoryLiteralCurrentProductSquare432 hs s X X' U U' cutF cutC η K a
    rX rC Gin Gin' hGin.liftIso z ζ i j p

def actualOldHistoryLiteralActualResidualRead432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldHistoryCompressionResidualExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOldHistoryCompressionResidualExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree:=
  actualOldHistoryLiteralResidualFromFlatSquare432 hs s X X' U U' cutF cutC η K a rX rC
    hx hu Gin Gin' hGin z ζ
    (actualOldHistoryLiteralProductSquareNative432 hs s X X' U U' cutF cutC η K a rX rC
      hx hu Gin Gin' hGin z ζ)

def actualOldHistoryLiteralActualResolventRead432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldHistoryCompressionResolventExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOldHistoryCompressionResolventExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree:=
  actualOldHistoryLiteralResolventAgreement432 hs s X X' U U' cutF cutC η K a rX rC
    hx Gin Gin' z ζ
    (actualOldHistoryLiteralActualResidualRead432 hs s X X' U U' cutF cutC η K a rX rC
      hx hu Gin Gin' hGin z ζ)

end Step17Source.Occupied.Marked
