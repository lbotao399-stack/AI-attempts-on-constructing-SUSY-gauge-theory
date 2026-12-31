import ActualFirstUncutStationaryFromProtectedTable432

/-! Literal end-to-end numerical first stationary graph/R/uf producer
from the actual same-tag protected per-bond geometry, full uncut
hard-fine tree stationary jet, actual variable-m compression and
fixed measured symmetry/axial bank. This does not prove source
analytic branch/gap or arbitrary cutoff chart support. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
variable {N M:ℕ+}{I Read:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(m:ℕ)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
  (tree:ActualStationaryPaperTree (N*2))(η K a:ℝ)
  (readX:(Paper.Lattice N×Fin 4)→List Read)
  (readC:(Paper.Lattice M×Fin 4)→List Read)
local notation "J0"=>actualFirstTableUncutStationaryHardJet432 step hNM cutN cutOut Ucopy T tree

/-- Actual Gout evaluated on raw repaired physical Wstar, with the
true standard centered coordinate map applied exactly once. This
fixed fitted bank is not recomputed at a new held z. -/
def actualFirstMeasuredGoutFromProtectedTable432
    (inc:ActualStationaryAxisIncidence M)(Wstar:Paper.GaugeField M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstMeasuredGoutFromHardJet432 step.L m step.hL J0 cutN cutOut
    η K a readX readC inc (actualCenteredCoarseField M cutOut Wstar)

/-- Negative compression log degree2 on the same actual physical
full stationary hard jet; actual Iin=0 on first step. -/
def actualFirstMeasuredRoutFromProtectedTable432 (lo hi:ℝ):ActualStationaryScalarTensor M:=
  actualFirstMeasuredRoutFromHardJet432 step.L m step.hL J0 cutN cutOut
    η K a readX readC lo hi

def actualFirstMeasuredUfFromProtectedTable432
    (inc:ActualStationaryAxisIncidence M)(lo hi:ℝ):ℝ:=
  actualStationaryMeasuredUf inc
    (actualFirstMeasuredRoutFromProtectedTable432 step hNM m cutN cutOut Ucopy T tree
      η K a readX readC lo hi)

end Step17Source.Occupied.Marked
