import StressChannels
import CancelScale

/-!
# Translation on the entire label space at the original radius
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem stress_from_local : Claim := by
  intro T s w ν V h f ρ τ r d m uf
  let A := action (T.field V h)
  suffices eq : ∀ μ, A (T.field (T.momentumDensity μ) f) = A (T.U.P μ) from eq ν
  apply translate_components
  intro a b
  apply cancel_scale s.a_pos
  have e := (variation_density s d m uf a b V).symm
  rw [left_channel s w d m uf, right_channel s w d m uf, s.charge_mixed] at e
  simpa only [map_smul, map_sum] using e

#print axioms LocalStress.stress_from_local
end LocalStress
