import ActualCorrectedSymWholeCompressionReadJan02
import ActualOldHistoryLiteralFlatProductRead432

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

/-- Actual flat product at same ζ but zero wave, both true
fields identity and both complete incoming stationary banks
scaled zero. Full flat coefficient agreement holds without
any assumption on values of physical Gin or Gin'. -/
def actualCorrectedSymLiteralFlatProductAgreementJan02(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ).flat
      (actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ).flat
      (fun _=>True):=
  actualCorrectedSymLiteralRawProductAgreementJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    (Gin.scale 0) (Gin'.scale 0) (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) 0 ζ

local notation "F" z ζ=>actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ
local notation "F'" z ζ=>actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ
local notation "hR" z ζ=>actualCorrectedSymLiteralRawProductAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a
  rX rY rC hx hy hu Gin Gin' hGin z ζ
local notation "hF" z ζ=>actualCorrectedSymLiteralFlatProductAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a
  rX rY rC Gin Gin' hGin z ζ

/-- The explicit pairing shape is the structural map determined
by the original constructor at each side. This square says
both paths select the same actual flat label; no whole-matrix
or numerical equality is assumed. It is the structural
constructor induction of the companion mathematical note. -/
theorem actualCorrectedSymLiteralFlatProductCoefficientJan02(z ζ:ℂ)
    (hSquare:∀i j p,(hF z ζ).shape i j ((F z ζ).shape i j p)=
      (F' z ζ).shape i j ((hR z ζ).shape i j p)):
    ∀i j p,(F z ζ).flat.coeff i j ((F z ζ).shape i j p)=
      (F' z ζ).flat.coeff i j ((F' z ζ).shape i j ((hR z ζ).shape i j p)):=by
  intro i j p
  rw [←hSquare]
  exact (hF z ζ).coefficient i j ((F z ζ).shape i j p) (fun _ _=>trivial)

def actualCorrectedSymLiteralResidualFromFlatSquareJan02(z ζ:ℂ)
    (hSquare:∀i j p,(hF z ζ).shape i j ((F z ζ).shape i j p)=
      (F' z ζ).shape i j ((hR z ζ).shape i j p)):
    ActualCountablePathReadAgreement432
      (actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ)
      (actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ) agree:=
  actualCorrectedSymLiteralResidualAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
    hx hy hu Gin Gin' hGin z ζ
    (actualCorrectedSymLiteralFlatProductCoefficientJan02 hs s X X' Y Y' U U' cutF cutC η K a
      rX rY rC hx hy hu Gin Gin' hGin z ζ hSquare)

end Step17Source.Occupied.Marked
