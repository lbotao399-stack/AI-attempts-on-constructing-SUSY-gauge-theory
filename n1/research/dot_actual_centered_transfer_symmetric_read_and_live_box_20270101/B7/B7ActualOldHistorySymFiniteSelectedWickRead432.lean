import ActualOldHistorySymLiteralSharpWickRead432
import ActualOldLaterResolvedWickCommonRead432

/-! Direct finite O/C read on all nine complete actual symmetric
history primitives, using the original held RHS X, independent
Vstar/P1 and Ustar. Keep chosen structural finite labels from
the same base, transport by actual literal physical path read
agreement, not numerical z0=z or unsymmetrized shape. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Vs Vs':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hvs:∀e,(∀b∈rVs e,agree b)→Vs e=Vs' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)
variable (z:ℂ)
local notation "WB"=>actualOldHistorySymSharpWickExplicit432 hs s X Vs U cutF cutC η K a rX rVs rC Gin z
local notation "WB'"=>actualOldHistorySymSharpWickExplicit432 hs s X' Vs' U' cutF cutC η K a rX rVs rC Gin' z
local notation "H"=>actualOldHistorySymActualSharpWickRead432 hs s X X' Vs Vs' U U'
  cutF cutC η K a rX rVs rC hx hvs hu Gin Gin' hGin z

variable (keep:ActualOldPrimitiveFiniteSelection432 N M WB)

/-- Finite resolver receives the actual literal all-nine
physical symmetric history read result, including actual
flat comparison on sharp Ep/Eh. Existing selected labels
are transported before exterior read; no hand-supplied
separate O/C banks. -/
def actualOldHistorySymFiniteWickReadAgreement432:
    ActualOldResolvedWickReadAgreement432
      (actualOldResolveWick432 N M s.L cutF cutC WB keep)
      (actualOldResolveWickOnChart432 s.L cutF cutC H keep) agree:=
  actualOldResolveWickOnChartReadAgreement432 s.L cutF cutC H keep

def actualOldHistorySymFiniteOpenReadAgreement432:=
  (actualOldHistorySymFiniteWickReadAgreement432 hs s X X' Vs Vs' U U' cutF cutC η K a
    rX rVs rC hx hvs hu Gin Gin' hGin z keep).physicalOpen

def actualOldHistorySymFinitePairReadAgreement432:=
  (actualOldHistorySymFiniteWickReadAgreement432 hs s X X' Vs Vs' U U' cutF cutC η K a
    rX rVs rC hx hvs hu Gin Gin' hGin z keep).physicalPair

end
end Step17Source.Occupied.Marked
