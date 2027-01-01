import ExactContacts.Requirements

/-!
# The common family used at all selected couplings

Use one seed for the two tori, one list of measured fields
and one pair of actions on the entire filtration.
-/

noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace ExactContacts
open LatticeDag.Compact GoT.Theory LatticeDag.ChargeWitness MagneticVacuum
open IndexRoot NativeStages

open SelectedVacua

namespace Seed
variable {tr : Trajectory} (s : Seed tr)
  (l : Selection (ordinary s.derived.ordered) → Mixture)
  (o : Selection (s.derived.programme l).R → Moves)
  (p : Profiles s.small) (r : ℕ) (j : Currents)


theorem regular_fields : Jet.Regular (s.derived.fields l r).R := s.field_regular

def asks := Requirements (s.derived.programme l)
  (Jet.physical (s.derived.programme l) o) (s.derived.notes r)
  (s.derived.auxiliary l p) j (s.derived.fields l r) (s.regular_fields l r)

end Seed
end ExactContacts
