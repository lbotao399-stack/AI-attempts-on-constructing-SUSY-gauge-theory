import ExactContacts.Seed
import LatticeDag.Ordered.Root
import LatticeOpen.Scalar

/-!
# The fields of a single programme

The exact mean used for the ordinary scalar is the A mean. At the
trajectory mass use the existing tied scalar, without estimating it.
In both branches add the unit jet to obtain the ordered scalar.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeOpen Recon.Quarter
namespace ExactContacts

local instance : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)

structure Profiles {tr : Trajectory} (b : Box tr) where
  f : Test
  g : Test
  f_nonneg : ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0
  g_nonneg : ∀ x, 0 ≤ (g x).re ∧ (g x).im = 0
  f_int : ∫ x, f x ≠ 0
  g_int : ∫ x, g x ≠ 0
  sep : LatticeGap.Xi.SepP b.d [f,g]

namespace Seed
variable {tr : Trajectory} (s : Seed tr)

def programme (l : Selection (ordinary s.ordered) → Mixture) : Programme :=
  ⟨tr,ordinary s.ordered,l⟩

variable (l : Selection (ordinary s.ordered) → Mixture) (p : Profiles s.small) (r : ℕ)

def auxiliary : LatticeGap.Xi.Auxiliary (s.programme l) where
  d := s.small.d
  d_pos := s.small.pos
  lattice := s.small.lattice
  lattice_side := s.small.side
  Z := s.Z
  Z_pos := s.Z_pos
  R0 := ordinary s.ordered0
  R0_massless h := congrArg ordinary (s.equal_at_zero h).symm
  f := p.f
  g := p.g
  f_nonneg := p.f_nonneg
  g_nonneg := p.g_nonneg
  f_int := p.f_int
  g_int := p.g_int
  sep := p.sep

def notes : Notes tr :=
  ⟨ordinary (atZero s.ordered0),meanScalar (tr := tr) (ordinary (atZero s.ordered0)),
    homogeneous,fun μ V => lrefl (μ - 1) V,1 / (32 * 3 ^ r)⟩

def fields : Ordered.Fields (s.programme l) :=
  ⟨s.ordered,orderedScalar (ordinary s.ordered) (tiedScalar (ordinary s.ordered) (s.notes r)),
    s.ordered0,orderedScalar (ordinary (atZero s.ordered0)) (s.notes r).z⟩

theorem spacing : ∃ j : ℕ, (s.notes r).a₀ = 1 / (32 * 3 ^ j) := ⟨r,rfl⟩

theorem plus_aux : PlusClause (s.auxiliary l p) := s.plus_plain

end Seed
end ExactContacts
