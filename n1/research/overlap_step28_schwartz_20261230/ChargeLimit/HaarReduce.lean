import ChargeLimit.HaarLiteral
import ChargeLimit.HaarTogether

/-! Simultaneous reconstruction of the coarse link and plaquette
coordinates with the remaining fine links supplied as background. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

abbrev Retained (N : ℕ+) := GaugeField N × Links (Square N)

abbrev product (N : ℕ+) : Measure (Retained N) :=
  (gaugeMeasure N).prod (law (Square N))

def retain (U : GaugeField (N*2)) : Retained N := (fermionLinks U,squares U)

def rebuild (U : GaugeField (N*2)) (X : Retained N) : GaugeField (N*2) :=
  (coarse N).together (faces N) (U,X)

theorem retain_rebuild (U : GaugeField (N*2)) (X : Retained N) :
    retain (rebuild U X) = X := by
  refine Prod.ext ?_ ?_
  · change fermionLinks (rebuild U X) = _
    rw [rebuild,Chart.together,coarse_fixed,← coarse_eq,Chart.read_fill]
  change squares (rebuild U X) = _
  rw [rebuild,Chart.together,← faces_eq,Chart.read_fill]

lemma rebuild_continuous (N : ℕ+) :
    Continuous (fun p : GaugeField (N*2) × Retained N => rebuild p.1 p.2) :=
  (coarse N).together_cont (faces N)

theorem rebuild_law (N : ℕ+) :
    MeasurePreserving (fun p : GaugeField (N*2) × Retained N => rebuild p.1 p.2)
      ((gaugeMeasure (N*2)).prod (product N)) (gaugeMeasure (N*2)) :=
  (coarse N).together_law (faces N)

lemma retain_trivial (N : ℕ+) : retain (trivialField (N*2)) = (1:Retained N) := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · change fermionLinks (trivialField (N*2)) x = 1
    simp [fermionLinks,trivialField]
  change squares (trivialField (N*2)) x = 1
  simp [squares,plaquette,trivialField]

lemma rebuild_self (U : GaugeField (N*2)) : rebuild U (retain U) = U := by
  change (faces N).fill ((coarse N).fill U (fermionLinks U)) (squares U) = _
  rw [← coarse_eq,← faces_eq,Chart.fill_read,Chart.fill_read]

lemma rebuild_trivial (N : ℕ+) :
    rebuild (trivialField (N*2)) (1:Retained N) = trivialField (N*2) := by
  rw [← retain_trivial,rebuild_self]

end ChargeLimit.Haar
