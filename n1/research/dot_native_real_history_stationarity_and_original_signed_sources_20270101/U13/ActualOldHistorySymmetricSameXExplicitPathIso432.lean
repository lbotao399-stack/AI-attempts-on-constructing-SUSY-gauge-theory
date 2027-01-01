import ActualOldHistorySymmetricSameXPrimitives432

/-! Direct actual cumulative FINAL symmetry extension raw/flat path shape
with explicit recursion instead of rfl on variable inverse powers.
This is the corrected exact structural receiver for the new
ActualOldHistorySymmetricSameXPrimitives432 source. No change to
numerical coefficient formulas, same X and true Gin. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)

variable (X X':Paper.GaugeField N)(Ustar Ustar':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rX':(Paper.Lattice N×Fin 4)→List Read)
variable (rC rC':(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')

local notation "S0"=>actualOldHistoryCurrentS432 s X cutF a rX
local notation "S1"=>actualOldHistoryCurrentS432 s X' cutF a rX'
local notation "P0"=>actualOldHistorySymCurrentP0432 hs X cutF η K a rX
local notation "P1"=>actualOldHistorySymCurrentP0432 hs X' cutF η K a rX'
local notation "B0"=>actualOldHistorySymCurrentB432 hs X cutF η K a rX Gin
local notation "B1"=>actualOldHistorySymCurrentB432 hs X' cutF η K a rX' Gin'
local notation "H0"=>actualOldHistorySymCurrentH432 hs s Ustar cutC η K a rC
local notation "H1"=>actualOldHistorySymCurrentH432 hs s Ustar' cutC η K a rC'
local notation "A0" => fun zz=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s zz X cutF rX a
local notation "A1" zz=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s zz X' cutF rX' a

def actualOldHistorySymCurrentProductIso432(z w ζ ξ:ℂ):
    ActualOldColorPathLiftIso432
      (actualCompressionProductBank S0 P0 B0 H0 z ζ (A0 ζ))
      (actualCompressionProductBank S1 P1 B1 H1 w ξ (A1 ξ)):=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uP:=actualOldHistorySymmetricProjectionIso432 hs X X' cutF η K a rX rX' 1
  let uB:ActualOldColorPathLiftIso432 B0 B1:=
    (ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP)
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) Ustar Ustar' cutC η K a rC rC' s.L
  let uA:ActualOldColorPathLiftIso432 (A0 ζ) (A1 ξ):=
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  ActualOldColorPathLiftIso432.compressionProduct uS uP uB uH uA z w ζ ξ

/-- Direct same actual raw/flat original product with explicit
full typed path and lift map. Flat Gin has all same path labels,
zero scalar only; no arbitrary empty comparison. -/
def actualOldHistorySymPairedCompressionExplicitIso432(z ζ:ℂ):
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw:=actualCompressionProductBank S0 P0 B0 H0 z ζ (A0 ζ)
  flat:=actualCompressionProductBank
    (actualOldHistoryCurrentS432 s (fun _=>1) cutF a rX)
    (actualOldHistorySymCurrentP0432 hs (fun _=>1) cutF η K a rX)
    (actualOldHistorySymCurrentB432 hs (fun _=>1) cutF η K a rX (Gin.scale 0))
    (actualOldHistorySymCurrentH432 hs s (fun _=>1) cutC η K a rC) 0 ζ
    (actualOldHistoryCellCorrectorBank432 hs s ζ (fun _=>1) cutF rX a)
  shape:=(actualOldHistorySymCurrentProductIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0 ζ ζ).shape
  sameLift:=(actualOldHistorySymCurrentProductIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0 ζ ζ).lift

def actualOldHistorySymCompressionResidualExplicitIso432(z ζ:ℂ):=
  actualCompressionGroupedResidual
    (actualOldHistorySymPairedCompressionExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z ζ)
    s.L X rX a

def actualOldHistorySymCompressionResidualBetweenIso432(z w ζ ξ:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistorySymCompressionResidualExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z ζ)
      (actualOldHistorySymCompressionResidualExplicitIso432 hs s X' Ustar' cutF cutC η K a rX' rC' Gin' w ξ):=
  -- grouped residual Path and lift are literally raw product Path/lift.
  ⟨(actualOldHistorySymCurrentProductIso432 hs s X X' Ustar Ustar' cutF cutC η K a
    rX rX' rC rC' Gin Gin' uG z w ζ ξ).shape,
   (actualOldHistorySymCurrentProductIso432 hs s X X' Ustar Ustar' cutF cutC η K a
    rX rX' rC rC' Gin Gin' uG z w ζ ξ).lift⟩

def actualOldHistorySymCompressionResolventExplicitIso432(z ζ:ℂ):=
  actualCompressionCountableInverse (A0 ζ)
    (actualOldHistorySymCompressionResidualExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z ζ)

def actualOldHistorySymCompressionResolventBetweenIso432(z w ζ ξ:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistorySymCompressionResolventExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z ζ)
      (actualOldHistorySymCompressionResolventExplicitIso432 hs s X' Ustar' cutF cutC η K a rX' rC' Gin' w ξ):=
  ActualOldColorPathLiftIso432.compressionInverse ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
    (actualOldHistorySymCompressionResidualBetweenIso432 hs s X X' Ustar Ustar' cutF cutC η K a
      rX rX' rC rC' Gin Gin' uG z w ζ ξ)

end Step17Source.Occupied.Marked
