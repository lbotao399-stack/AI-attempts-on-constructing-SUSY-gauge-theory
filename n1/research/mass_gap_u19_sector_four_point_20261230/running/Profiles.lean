import SectorRunning.Target
import SectorFourth.Packet

/-! A real radial unit-mass bump, its dilations and the reflected two-point tests. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

def twice {X : Type} (a b : X) : Fin 4 → X := ![a,b,a,b]

structure PairProfile where
  f : Fin 2 → Test
  g : Fin 2 → Test
  reflected : ∀ i x, g i x = conj (f i (mirror x))
  time : TimeOrdered f
  full : TimeOrdered ![g 1,g 0,f 0,f 1]

def PairProfile.doubled (u : PairProfile) : Fin 4 → Test := ![u.g 1,u.g 0,u.f 0,u.f 1]

structure Radial (r : ℝ) where
  b : Test
  nonneg : ∀ x, 0 ≤ (b x).re
  real : ∀ x, (b x).im = 0
  symm : ∀ x y, ‖x‖ = ‖y‖ → b x = b y
  unit : (∫ x, b x) = 1
  support : tsupport b ⊆ Metric.closedBall 0 r

def centre (r h : ℝ) (two side : Bool) : Fin 2 → ℝ :=
  ![h, h + gap r (distance two) side]

structure ProfilesAt (r d : ℝ) where
  radius : 0 < r ∧ r ≤ 1/16
  spacing : 0 < d
  shift : ℝ
  positive : 1 ≤ shift
  base : Radial r
  row : Bool → Bool → PairProfile
  formula : ∀ two side j x, (row two side).f j x =
    base.b (d⁻¹ • x - timePoint (centre r shift two side j)) / (d:ℂ)^4

#print axioms SectorRunning.twice
#print axioms SectorRunning.PairProfile
#print axioms SectorRunning.PairProfile.doubled
#print axioms SectorRunning.Radial
#print axioms SectorRunning.centre
#print axioms SectorRunning.ProfilesAt

end SectorRunning
end
