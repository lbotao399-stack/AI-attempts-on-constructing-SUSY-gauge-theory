import ExactContacts.Data
import LatticeOpen.Choices
import IndexRoot.Clause

/-! # The scalar and field laws for the chosen programme -/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeOpen Recon.Quarter
namespace ExactContacts.Seed

variable {tr : Trajectory} (s : Seed tr)
  (l : Selection (ordinary s.ordered) → Mixture) (p : Profiles s.small) (r : ℕ)

include l in
theorem scalar_at_zero (h : tr.Massless) :
    tiedScalar (ordinary s.ordered) (s.notes r) = (s.notes r).z := by
  have q : atZero (ordinary s.ordered) = (s.notes r).R := by
    rw [s.equal_at_zero h]; rfl
  exact tiedScalar_massless h q (LatticeMap.vacuumNonzero (s.programme l))

theorem massless_fields (h : tr.Massless) :
    Massless (s.programme l) (s.notes r) (s.fields l r) := by
  refine ⟨h,?_,s.equal_at_zero h,?_⟩
  · change (ordinary s.ordered).ren = _
    rw [s.equal_at_zero h]; rfl
  change orderedScalar (ordinary s.ordered) (tiedScalar _ _) = _
  rw [s.scalar_at_zero l r h,s.equal_at_zero h]
  rfl

theorem exterior : NullTwist.exteriorTest (s.fields l r).R0 (s.notes r).G :=
  IndexRoot.exterior_of_aligned s.aligned _

theorem laws {j k : ℕ} (a : ExplicitLattice tr j k) :
    OneMap.Renorm (s.auxiliary l p) (s.notes r) := by
  have q : Covariant (s.notes r).R :=
    covariant_of_ren (R := ordinary s.ordered0) rfl (ordinary_covariant s.covariant0)
  exact renorm_exact (D := s.notes r) (X := s.auxiliary l p)
    (a.grid (s.spacing r)) (Ordered.vac_zero (s.programme l))
    (ordinary_covariant s.covariant) q rfl (s.plus_aux l p)

theorem plane_law : QuarterCovariant (s.programme l).R := ordinary_quarter s.quarter

end ExactContacts.Seed
