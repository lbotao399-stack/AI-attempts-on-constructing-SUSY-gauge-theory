import Recon.Proof.WordSpace
import Recon.Proof.PoincareAction
import Recon.Proof.RealTimeFields
import Recon.Proof.CovariantCyclic
import Recon.Proof.TubeContinuation
import Recon.Proof.Swap

/-!
# Reconstruction without open premises

All six leaves of `built_of_leaves` are proved. What remains is data of the correlation functions: the clauses `Axioms S G o`. For the lattice these are
the six fields of `LatticeFacts P E`, and `Chosen P E` says that `P.limit` is the theory that exists here.
-/

namespace Recon
open LatticeGap LatticeDag.FieldNodes

theorem closedLeaves : ClosedLeaves := ⟨wordSpace, poincareAction, realTimeFields, covariantCyclic, tubeContinuation, swap⟩

/-- Correlation functions with the Euclidean axioms give a theory. -/
theorem built : ∀ S G o, Axioms S G o → ∃ M, Built S G o M := fun _ _ _ h =>
  built_of_leaves wordSpace poincareAction realTimeFields covariantCyclic tubeContinuation swap h

/-- The same for the limits of the lattice. -/
theorem builtLattice : ∀ (P : Programme) (E : Euclid P), LatticeFacts P E → Chosen P E → ∀ s, Built s.S (E.G s) (E.o s) (P.limit s) :=
  fun _ _ l ch s => LatticeDag.FieldNodes.built l closedLeaves ch s

/-- Four nodes of the statement package from data of the lattice only. -/
theorem latticeNodes : ∀ (P : Programme) (E : Euclid P), LatticeFacts P E → Chosen P E →
    P.Tie ∧ P.FieldOperators ∧ P.GradedLocality ∧ P.LorentzRestored := fun _ _ l ch =>
  ⟨tie_of_leaves l closedLeaves ch, fieldOperators_of_leaves l closedLeaves ch, gradedLocality_of_leaves l closedLeaves ch,
    lorentzRestored_of_leaves l closedLeaves ch⟩

end Recon
