import ActualOldStationaryMeasuredDegreePositiveMass432

/-! Finite actual canonical axial *occurrence* roster candidate.
The current native imported CanonicalGraphKey/Decode are unlocated.
This module specifies a finite replacement, not a definitional claim
about the imported key. The occurrence ordinal must be retained even
when two entries decode to the same geometric signed hit. -/
noncomputable section
namespace Step17Source.Occupied.ActualCanonicalAxialOccurrenceRosterJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped BigOperators

variable {E Hit : Type} [Fintype E]
variable (k : ℕ) (hits : E → List Hit)

/-- Full ordered tuple of raw arguments, and independent actual occurrence
ordinal for each argument. Do not deduplicate a list by its physical face. -/
abbrev OccurrenceKey :=
  Σ args : Fin k → E, (q : Fin k) → Fin (hits (args q)).length


def occurrence (p : OccurrenceKey k hits) (q : Fin k) : Hit :=
  (hits (p.1 q)).get (p.2 q)

/-- Exact finite graph decoder to the literal original numerical bank.
One route per (i,j) is represented here; if the actual runtime has
multiple endpoint-route occurrences, use an additional finite sigma
index, preserving each route separately before applying this adapter. -/
structure CanonicalOccurrenceBank (N : ℕ+) (inc : ActualStationaryAxisIncidence N) where
  argsHit : SpinSite N → E → List Hit
  decode : ∀ i j : SpinSite N,
    OccurrenceKey k (argsHit i) → ActualStationaryGraphDegreeKey N k inc i j

variable {N : ℕ+} (inc : ActualStationaryAxisIncidence N)
variable (C : CanonicalOccurrenceBank (E:=E) (Hit:=Hit) k N inc)
variable {Read : Type}

def actualCandidateDegreeBank (U : Paper.GaugeField N) (B : ActualStationaryGraphTensor N k)
    (r : ActualStationaryLink N → List Read) (stride : ℕ) (a : ℝ) :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  actualStationaryPeriodicDegreeBank inc (fun i _ => OccurrenceKey k (C.argsHit i))
    C.decode U B r stride a

/-- No claim deleting an original occurrence. An exact runtime receipt
is a per-entry equivalence with its actual decoder; equality of signed
numeric matrices alone is explicitly insufficient. The genuine
equivalence remains to be supplied by the original imported definition. -/
structure OriginalCanonicalRosterReceipt
    (Key : SpinSite N → SpinSite N → Type)
    (decode : ∀ i j, Key i j → ActualStationaryGraphDegreeKey N k inc i j) where
  iso : ∀ i j, Key i j ≃ OccurrenceKey k (C.argsHit i)
  decode_eq : ∀ i j p, decode i j p = C.decode i j (iso i j p)

def OriginalCanonicalRosterReceipt.actualFintype
    {Key : SpinSite N → SpinSite N → Type}
    {decode : ∀ i j, Key i j → ActualStationaryGraphDegreeKey N k inc i j}
    (R : OriginalCanonicalRosterReceipt k inc C Key decode) (i j : SpinSite N) :
    Fintype (Key i j) :=
  Fintype.ofEquiv _ (R.iso i j).symm

end Step17Source.Occupied.ActualCanonicalAxialOccurrenceRosterJan02
end
