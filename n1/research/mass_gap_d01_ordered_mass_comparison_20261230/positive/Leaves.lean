import PositiveMass.Uniform
import OrderedMass.Boxes

/-! Consequences for the precise ordered and plain B7 leaves. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}

theorem tolerance_eventually (hη : 0 < η) : ∀ᶠ N in atTop, tolerance N ≤ η :=
  tolerance_limit.eventually (ge_mem_nhds hη)

theorem Uniform.inside
    (h : Uniform (wordO R z) (wordO D.R D.z)) :
    InsideComparison R z D := by
  obtain ⟨r,h⟩ := h
  refine ⟨fun A _ => r A,Eventually.of_forall fun i => ?_⟩
  intro A k δ M η _ _ hη
  filter_upwards [h A k M,eventually_ge_atTop i,tolerance_eventually hη]
    with N h hi he w hw
  exact (h i hi w hw.len hw.label hw.norm).trans he

theorem Uniform.massO
    (h : Uniform (wordO R z) (wordO D.R D.z)) :
    MassComparisonO R z D :=
  mass_of_boxes h.inside

theorem Uniform.mass
    (h : Uniform (wordVal R z) (wordVal D.R D.z)) :
    MassComparison R z D := by
  obtain ⟨r,h⟩ := h
  intro A k ρ ε _ _
  refine ⟨r A,Eventually.of_forall fun i => ?_⟩
  intro η hη
  filter_upwards [h A k 1,eventually_ge_atTop i,tolerance_eventually hη]
    with N h hi he w hw
  exact (h i hi w hw.len hw.label hw.norm).trans he

theorem mass_and_tie (hp : passes D X) :
    MassComparison (carry D) (tiedScalar (carry D) D) D ∧
    MassComparisonO (carry X) X.z X ∧ MassComparisonO (carry X) (follow X) X :=
  ⟨hp.tied.mass,hp.ordered.massO,hp.adjusted.massO⟩

#print axioms PositiveMass.tolerance_eventually
#print axioms PositiveMass.Uniform.inside
#print axioms PositiveMass.Uniform.massO
#print axioms PositiveMass.Uniform.mass
#print axioms PositiveMass.mass_and_tie

end PositiveMass
end
