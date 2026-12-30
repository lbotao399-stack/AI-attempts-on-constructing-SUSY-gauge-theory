import SectorGap.MicroSharp
import Recon.Proof.KernelInsert

/-!
# The coefficient estimate in the selected lattice limit

Use the same word limit as the proof of EuclideanExpansion. The raw
order-twelve bound has a specified power for each functional. The
subsequent regularization in the ring proof keeps only polynomial
growth, which would lose the exponent needed here.
-/

open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi LatticeDag.RingSplit

namespace SectorGap.Micro

def Pairs (T : Theory) : Prop :=
  ∀ V ∈ T.dim 6, ∀ W ∈ T.dim 6, Sharp T V W

theorem pairs {P : Programme} {E : Euclid P}
    (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (core : ExpansionBound P)
    (s : Selection P.R) (zero : EnergyZero (P.limit s).T) : Pairs (P.limit s).T := by
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨e,he,hω⟩ := ChargeWitness.exists_limitA words s B
  have r := rep_of_limit words s B strictMono_id he hω
  obtain ⟨z,number,_⟩ := Recon.Regular.number_of_insert Recon.Regular.point_insert _ _ _ cl r
  have bound := core s B.onto zero _ _ _ strictMono_id he hω 6 6 12
    (show Even (6+6+12 : ℕ) from ⟨12,rfl⟩) (by decide)
  intro V hv W hw
  exact sharp (dim_five B) bound number hv hw

end SectorGap.Micro

#print axioms SectorGap.Micro.pairs
