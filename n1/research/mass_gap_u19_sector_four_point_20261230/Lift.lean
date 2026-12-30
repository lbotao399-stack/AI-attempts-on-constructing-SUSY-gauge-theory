import SectorFourth.Bare
import SectorFourth.Packet

/-! Transport the same two dimension-three labels into all fourteen words. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}
variable {M : Mixture}

structure Lift (M : Mixture) where
  change : Label →ₗ[ℂ] Label
  filtered : ∀ v ∈ Label.dim 6, change v ∈ Label.dim 6
  phase : ℂ
  phase_sq : phase ^ 2 = 1
  adjoint : ∀ p, M.read (phase • change (sourceMass (!p))) =
    M.T.star (M.read (change (sourceMass p)))

def Lift.label (l : Lift M) : Slot → Label
  | .inr i => l.change (sourceMass (plus i))
  | .inl i => l.phase • l.change (sourceMass (!plus i))

def Lift.packet (l : Lift M) (f : Profiles) : Packet M where
  v := l.label
  profiles := f
  dim := fun i => l.filtered _ (mass_dimension (plus i))
  star := fun i => l.adjoint (plus i)

theorem Lift.even (l : Lift M) (j : Fin 7) : l.phase^(sites j).length = 1 := by
  have e := l.phase_sq
  have e' : l.phase^4 = 1 := by rw [show 4 = 2 * 2 from rfl,pow_mul,e,one_pow]
  fin_cases j
  · exact e'
  all_goals exact e

theorem Lift.operator (l : Lift M) (i : Site) :
    l.label (.inr i) =
      l.change (sign i • singlet (spin (plus i) false) (spin (plus i) true)) := by
  rw [label,mass_from_pair]
  rfl

#print axioms SectorFourth.Lift
#print axioms SectorFourth.Lift.label
#print axioms SectorFourth.Lift.packet
#print axioms SectorFourth.Lift.even
#print axioms SectorFourth.Lift.operator

end SectorFourth
end
