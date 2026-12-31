import SectorGap.DipoleWeight

/-!
# An exact scalar criterion for current spin

Both directions use the same mixture and names. The comparison
needed to interpolate from three rotations is the representation
part of the short-distance frame only.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.NameList
open Recon.Quarter
namespace SectorGap.Dipole

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {n : Names}

theorem named_current (h : HasNames n M) (i : Index) :
    M.read (current n i) = component M.T i := by
  simp only [current,component,Theory.bi,map_sum,map_smul,h.J]

theorem three_iff (B : Built S G o M) (pt : PointClauses S G o) (rot : RotationClauses G o)
    (r : ReflectionClauses S G o) (tr : TranslationClause G) (h : HasNames n M) :
    cost G o n ≤ 0 ↔ ∀ j, matchesAt M.T (planes j) := by
  rw [cost_iff B pt rot r tr]
  have d (j) (i) : M.read (defect o n (j,i)) = 0 ↔
      M.T.rot (planes j) (component M.T i) = ∑ k, mat (planes j) i k • component M.T k := by
    simp only [defect,map_sub,sub_eq_zero,map_sum,map_smul,← B.rot,named_current h]
  exact ⟨fun a j i => (d j i).mp (a (j,i)),fun a p => (d p.1 p.2).mpr (a p.1 p.2)⟩

variable {P : Programme} {E : Euclid P}

theorem spin_iff (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (named : Named P n) (d : Action.NameDims n) (half : Action.HalfMultiplet P)
    (fr : ChargeSquare.RotationComparison P) :
    CurrentSpinHalf P ↔ ∀ s, EnergyZero (P.limit s).T → cost (E.G s) (E.o s) n ≤ 0 := by
  have B := built l c ch
  have a (s) := three_iff (B s) (l.points s) (l.rot s) (l.refl s) (l.trans s) (named s)
  constructor
  · intro spin s e
    apply (a s).mpr
    intro j
    exact (formula _ _).mpr (spin s e _ _)
  intro h s e A D
  have dims : ∀ μ γ, (P.limit s).T.J μ γ ∈ (P.limit s).T.dim 7 := by
    obtain ⟨a',r,H⟩ := half s e
    obtain ⟨k1,k2,k3⟩ := Action.dims_of_names (B s) (named s) d
    exact J_dim_of_half H k1.2 k2 k3
  have ro := (B s).rotations
  exact (formula _ (A,D)).mp (generate _ ro (fr s e ro) dims ((a s).mp (h s e)) _)

end SectorGap.Dipole

#print axioms SectorGap.Dipole.named_current
#print axioms SectorGap.Dipole.three_iff
#print axioms SectorGap.Dipole.spin_iff
