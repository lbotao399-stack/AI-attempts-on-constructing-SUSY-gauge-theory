import SdSignClaim

/-!
# A concrete homeomorphism of order dividing four
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

def turn : (ℂ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ)) ≃ₜ (ℂ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ)) where
  toFun y := (-y.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2,y.2.1)
  invFun y := (-y.1,y.2.2.2.2,y.2.1,y.2.2.1,y.2.2.2.1)
  left_inv := by intro y; simp
  right_inv := by intro y; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem period (y : (ℂ × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ))) : turn (turn (turn (turn y))) = y := by
  change (- - - - y.1,y.2) = y
  simp

#print axioms StandardSpectrum.turn
#print axioms StandardSpectrum.period
end StandardSpectrum
