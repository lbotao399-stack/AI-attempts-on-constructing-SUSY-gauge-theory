import B7ActualOldOccupiedRootwiseProtectedAverage432

/-! Operative complete protected H average with a single
global origin. Each original geometric source root is retained
as its own label and transported by the actual signed channel,
including improper graph endpoint reversal. Rootwise independent
averages are NOT used to infer global covariance. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
noncomputable section
variable {M:ℕ+}{Read:Type}
variable (G:ActualStationaryHChannel→ℂ→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (S:ActualStationaryHChannel→ℂ→PathMatrix (Slot M) (Slot M))
variable (cut:Paper.Lattice M)

/-- Exact global finite signed H projection of complete new
protected graph/scalar source about common origin, no row-
dependent channel. Every original rooted source label can
later be reanchored physically with its full read support. -/
def actualOldOccupiedGlobalProtectedGraphAverage432(ω:ℂ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualOldProtectedPostGraphAverage432 (0:Paper.Lattice M) G ω

def actualOldOccupiedGlobalProtectedScalarAverage432(ω:ℂ):PathMatrix (Slot M) (Slot M):=
  actualOldProtectedPostScalarAverage432 (0:Paper.Lattice M) S cut ω

variable (ω:ℂ)
local notation "D"=>actualOldOccupiedGlobalProtectedGraphAverage432 G ω
variable (sourceRoot:∀h w i j,(G h w).Path i j→Paper.Lattice M)

/-- True underlying source root of each transformed complete
geometric graph path. For improper H read original reversed
endpoint pair and its actual source root, not output first
slot. The spin push changes spin labels but not these sites. -/
def actualOldOccupiedTransformedGraphSourceRoot432
    (i j:SpinSite M)(p:D.Path i j):Paper.Lattice M:=by
  let h:=p.1
  let t:=actualOldProtectedPostRootTranslation432 (0:Paper.Lattice M) h
  let i':SpinSite M:=(actualStationaryHSpatialInv h t i.1,p.2.1)
  let j':SpinSite M:=(actualStationaryHSpatialInv h t j.1,p.2.2.1)
  by_cases hh:actualStationaryHImproper h
  · let q:(G h (star ω)).Path j' i':=by
      have q0:=p.2.2.2
      simpa [actualOldOccupiedGlobalProtectedGraphAverage432,actualOldProtectedPostGraphAverage432,
        actualOldProtectedPostChannelGraph432,actualStationarySpinSpatialPush,
        h,t,i',j',hh] using q0
    exact actualStationaryHSpatial h t (sourceRoot h (star ω) j' i' q)
  · let q:(G h ω).Path i' j':=by
      have q0:=p.2.2.2
      simpa [actualOldOccupiedGlobalProtectedGraphAverage432,actualOldProtectedPostGraphAverage432,
        actualOldProtectedPostChannelGraph432,actualStationarySpinSpatialPush,
        h,t,i',j',hh] using q0
    exact actualStationaryHSpatial h t (sourceRoot h ω i' j' q)

/-- Genuine root is structurally attached alongside original
endpoint pair and complete path, not reselected by coefficient.
The original full transformed profile/guard/read support is
separate and must include the true transformed source root. -/
abbrev ActualOldOccupiedProtectedGraphAnchoredPath432(i j:SpinSite M):Type:=
  D.Path i j

end
end Step17Source.Occupied.Marked
