import B7ActualOldOccupiedPulledScalarProtectedBank432

/-! Physical rootwise H average of actual protected graph/
scalar transformed numerical banks. The common original root
is the physical output first graph site or canonical scalar
root on the same centered chart; no volume average. This
combines already literal pulled protected channel constructors
through exact finite H operation; actual complete orbit labels/
read and numerical hull registration still required. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {M:ℕ+}{Read:Type}
variable (G:Paper.Lattice M→ActualStationaryHChannel→ℂ→
  ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (S:Paper.Lattice M→ActualStationaryHChannel→ℂ→PathMatrix (Slot M) (Slot M))
variable (cut:Paper.Lattice M)

/-- Each original rooted graph is averaged about its SAME
first actual output site, not the lattice origin; actual
rooted channel constructors are the protected pulled banks
for that root. -/
def actualOldOccupiedRootwiseGraphProtectedAverage432(ω:ℂ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read where
  Path i j:=(actualOldProtectedPostGraphAverage432 i.1 (G i.1) ω).Path i j
  coeff i j p:=(actualOldProtectedPostGraphAverage432 i.1 (G i.1) ω).coeff i j p
  lift i j p:=(actualOldProtectedPostGraphAverage432 i.1 (G i.1) ω).lift i j p
  reads i j p:=(actualOldProtectedPostGraphAverage432 i.1 (G i.1) ω).reads i j p
  weight i j p:=(actualOldProtectedPostGraphAverage432 i.1 (G i.1) ω).weight i j p
  weight_nonneg i j p:=(actualOldProtectedPostGraphAverage432 i.1 (G i.1) ω).weight_nonneg i j p

local notation "root" i=>(actualCoarseCenteredSlot cut i).1.1

/-- Closed scalar root is the actual original canonical
scalar slot site in same centered chart. No new spin sum or
physical root count. -/
def actualOldOccupiedRootwiseScalarProtectedAverage432(ω:ℂ):PathMatrix (Slot M) (Slot M) where
  Path i j:=(actualOldProtectedPostScalarAverage432 (root i) (S (root i)) cut ω).Path i j
  finite i j:=(actualOldProtectedPostScalarAverage432 (root i) (S (root i)) cut ω).finite i j
  coef i j p:=(actualOldProtectedPostScalarAverage432 (root i) (S (root i)) cut ω).coef i j p
  weight i j p:=(actualOldProtectedPostScalarAverage432 (root i) (S (root i)) cut ω).weight i j p
  weight_nonneg i j p:=(actualOldProtectedPostScalarAverage432 (root i) (S (root i)) cut ω).weight_nonneg i j p

variable (rS:∀x h ω,ActualPathReadRegistry432 (S x h ω) Read)
def actualOldOccupiedRootwiseScalarProtectedAverageReads432(ω:ℂ):
    ActualPathReadRegistry432 (actualOldOccupiedRootwiseScalarProtectedAverage432 S cut ω) Read:=
  fun i j p=>actualOldProtectedPostScalarAverageReads432 (root i) (S (root i)) cut
    (rS (root i)) ω i j p

end
end Step17Source.Occupied.Marked
