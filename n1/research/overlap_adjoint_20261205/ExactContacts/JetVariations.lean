import ExactContacts.Prices
import FieldBasis.Tests

/-!
# Current variations from local tests on the original coefficients

Collecting the derivative slots does not change any shell reading.
Thus the tests and the installed variations use the same ordered
map as the exact contact identity.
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

namespace Jet
open FieldBasis TotalJets

variable {P : Programme} {A : Renormalization P.tr} {n : Names}
  {T : Fin 2 → Module.End ℂ Label}

theorem packed_tests :
    testsHalf old (packed A) n ↔ testsHalf old A n := by
  simp only [testsHalf,testsFor,localTests,matched,baseline,FieldBasis.residual,flux,packed_word]

theorem packed_ward :
    WardBesideHalf P (packed A) n ↔ WardBesideHalf P A n := by
  simp only [WardBesideHalf,FluxIsVariation,flux,packed_word]

theorem packed_pair :
    supplies (packed A) n T ↔ supplies A n T := by
  simp only [supplies,packed_ward]

theorem half (a : Regular A) (g : ListConditions n) :
    (∃ T, supplies A n T) ↔ testsHalf old A n := by
  simp only [← packed_pair (A:=A),← packed_tests (A:=A)]
  exact half_iff split a g

theorem improve (a : Regular A) (g : ListConditions n)
    (w : WardBesideHalf P A n) :
    ∃ T, supplies A n T ∧ ∀ α k j, T α (origin old k j) = n.δ α (origin old k j) := by
  obtain ⟨T,h,r⟩ := refine_pair split a g (packed_ward.mpr w)
  exact ⟨T,packed_pair.mp h,r⟩

end Jet

end ExactContacts
