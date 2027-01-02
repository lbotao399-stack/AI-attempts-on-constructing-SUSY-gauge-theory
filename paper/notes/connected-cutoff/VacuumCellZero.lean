import VacuumSum
import VacuumVolume
import VacuumWeight

/-! # The extensive contribution vanishes by the empty-word Ward test -/
namespace Paper.TileExpansion
open Filter
open scoped Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000
local notation "Test" => 𝓢(Space,ℂ)

theorem vacuum_cell_zero {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ} {P : Test}
    {L M : ℕ} {e : ℕ → Tile → Test}
    (hx : TileExpansion P chargeSequence chargeSpatialBump L M e)
    (hB : VacuumForm B)
    (h0 : Tendsto (fun r : ℕ × ℕ => B (chargeSequence r.1) (chargeSequence r.2))
      (atTop.curry atTop) (𝓝 0)) :
    ∀ᶠ N in atTop, B P (chargeSequence N) = 0 := by
  filter_upwards [eventually_ge_atTop (M+5)] with N hN
  obtain ⟨K,hK⟩ := hx.fixed_error_sum hB (chargeSequence N)
  refine extensive_constant_zero _ _ _ K (charge_weight_count hx.positive) hK ?_
  filter_upwards [vacuum_iterated_small _ h0] with R hR
  obtain ⟨S,hS,he⟩ := (hR.and (hx.inner_sum_cells hB N hN R)).exists
  exact he ▸ hS

end
end Paper.TileExpansion
