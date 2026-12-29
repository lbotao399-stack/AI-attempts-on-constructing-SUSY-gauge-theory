import EnergyMarginal
import EnergyWindow

/-!
# The atom at zero measures exactly the vacuum component
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward
variable {T : Theory}

theorem ground (M : Model T) (x : T.H) :
    marginal M.toBase x {0} = ENNReal.ofReal (‖⟪(T.Ω : T.H),x⟫_ℂ‖ ^ 2) := by
  have eq : M.J.μ x (Prod.fst ⁻¹' {0}) = M.J.μ x (Prod.fst ⁻¹' Iic (0:ℝ)) := by
    apply measure_congr
    filter_upwards [M.J.ae_jointSupport x] with p hp
    have nn := (norm_nonneg _).trans (M.J.support_future p hp)
    apply propext
    change p.1 = 0 ↔ p.1 ≤ 0
    exact ⟨fun t => t.le, fun t => le_antisymm t nn⟩
  have ev : spectralEvent (Prod.fst ⁻¹' Iic (0:ℝ)) = energySymbol 0 := by
    funext p
    by_cases t : p.1 ≤ 0 <;> simp [spectralEvent, energySymbol, t]
  have vac := M.J.vacuum_projection _ M.Z.fields.normalized M.Z.ground M.Z.unique x
  rw [marginal, Measure.map_apply measurable_fst (measurableSet_singleton _), eq,
      M.J.event (measurableSet_Iic.preimage measurable_fst), ev]
  change ENNReal.ofReal (‖M.J.cut 0 x‖ ^ 2) = _
  rw [vac, norm_smul, M.Z.fields.normalized, mul_one, M.vacuum]

#print axioms GoT.Energy.ground
end GoT.Energy
