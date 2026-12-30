import GnClaim

/-!
# Closability of the local polynomial action on its cyclic domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing MixedVacuum
namespace SectorGNS

def Closable {T : Theory} (Q : Fiber T) : Prop :=
  letI := Q.normed
  letI := Q.inner
  ∀ (A : localPoly T) (y : Q.H),
    ((0,y) : Q.H × Q.H) ∈ closure (Set.range (fun v : LinearMap.range Q.read =>
      ((v : Q.H),(Q.act A v : Q.H)))) → y = 0

def ClosableClaim : Prop :=
  ∀ {T : Theory}, Seed T → ∀ {φ Q}, Cyclic T φ Q → Closable Q

#print axioms SectorGNS.Closable
#print axioms SectorGNS.ClosableClaim
end SectorGNS
