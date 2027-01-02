import YM.CF.Gloss.Net
import YM.CF.Phase.LocalBills
/-! Exact original literal Pinning / term / bill / target / cabin
declarations from Buffered.Pinning. No alternate scalar law.
Original full pinning and reflection/Payer bound proof are separate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Buffered
open Function Fock Filter NormedSpace SU Lat Lattice Branch Cube Tenant Phase Mir Mir.Trip MeasureTheory Finset Reflect
open Gloss RG Scroll Spire
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B : Side} {c : Phase.Part m B}
structure Pinning (m B : Side) where
  pin : Stamp m B → Index m
  admissible (S : Stamp m B) (p : Branch.Grove (terr _) S) (h : S.card ≤ scallop B) :
    sanctioned m B S (some (pin S))

namespace Pinning

variable (p : Pinning m B)

def term (W : Scroll m B c) (S : Stamp m B) :=
  if S.card ≤ scallop B then W.value S (some (p.pin S)) else fun _ => 0

def bill (W : Scroll m B c) (a : costG m B) := Gloss.workQ a (p.term W a.2)
def target (a : costG m B) := ρx a.1 (p.pin a.2)

def cabin (W : Scroll m B c) (x : Pack m B) := ∑ i : costG m B, p.bill W i x
end Pinning
end YM.CF.Buffered
#print axioms YM.CF.Buffered.Pinning.cabin
