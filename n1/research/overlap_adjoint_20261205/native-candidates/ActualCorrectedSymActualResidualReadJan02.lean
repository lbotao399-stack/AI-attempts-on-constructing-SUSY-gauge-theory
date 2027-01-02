import ActualCorrectedSymCurrentProductSquareJan02
import ActualCorrectedSymProductReadIsoJan02

/-! Corrected split Fsigma and X, same literal original symmetric per-label read and shape algebra. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Y Y':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rY:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hy:∀e,(∀b∈rY e,agree b)→Y e=Y' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)
local notation "F" z ζ=>actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ
local notation "F'" z ζ=>actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ
local notation "hR" z ζ=>actualCorrectedSymLiteralRawProductAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a
  rX rY rC hx hy hu Gin Gin' hGin z ζ
local notation "hF" z ζ=>actualCorrectedSymLiteralFlatProductAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a
  rX rY rC Gin Gin' hGin z ζ

theorem actualCorrectedSymLiteralProductSquareNativeJan02(z ζ:ℂ):
    ∀i j p,(hF z ζ).shape i j ((F z ζ).shape i j p)=
      (F' z ζ).shape i j ((hR z ζ).shape i j p):=by
  intro i j p
  change (hF z ζ).liftIso.shape i j ((F z ζ).shape i j p)=
    (F' z ζ).shape i j ((hR z ζ).liftIso.shape i j p)
  rw [actualCorrectedSymLiteralRawProductReadIsoJan02,actualCorrectedSymLiteralFlatProductReadIsoJan02]
  exact actualCorrectedSymLiteralCurrentProductSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a
    rX rY rC Gin Gin' hGin.liftIso z ζ i j p

def actualCorrectedSymLiteralActualResidualReadJan02(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ)
      (actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ) agree:=
  actualCorrectedSymLiteralResidualFromFlatSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
    hx hy hu Gin Gin' hGin z ζ
    (actualCorrectedSymLiteralProductSquareNativeJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
      hx hy hu Gin Gin' hGin z ζ)

def actualCorrectedSymLiteralActualResolventReadJan02(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ)
      (actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ) agree:=
  actualCorrectedSymLiteralResolventAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
    hx Gin Gin' z ζ
    (actualCorrectedSymLiteralActualResidualReadJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
      hx hy hu Gin Gin' hGin z ζ)

end Step17Source.Occupied.Marked
