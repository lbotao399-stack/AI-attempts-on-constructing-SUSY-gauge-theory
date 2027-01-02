import ExactContacts.Closure

/-!
# Installing the actual fields and currents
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


variable (h : s.asks l o p r j)

def setting : Setting s.derived where
  limit := l
  tests := p
  r := r
  op := Jet.physical (s.derived.programme l) o
  names := j.namedFields (P:=s.derived.programme l) (A:=(s.derived.fields l r).R)
    (s.regular_fields l r) h.wardBeside
  list := (j.legal (P:=s.derived.programme l) (A:=(s.derived.fields l r).R)
    (s.regular_fields l r) h.wardBeside).1
  current := (j.legal (P:=s.derived.programme l) (A:=(s.derived.fields l r).R)
    (s.regular_fields l r) h.wardBeside).2
  estimates := s.estimates l o p r (Requirements.prices h)



end Seed

end ExactContacts
