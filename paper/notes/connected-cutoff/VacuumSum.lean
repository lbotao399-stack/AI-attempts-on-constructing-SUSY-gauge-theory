import VacuumShift

/-! # The stabilized inner limit, evaluated one cell at a time -/
namespace Paper.TileExpansion
open Filter
open scoped Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 1200000
local notation "Test" => 𝓢(Space,ℂ)
variable {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ} {P : Test} {h : ℕ → Test}
  {b : (Fin 3 → ℝ) → ℝ} {L M : ℕ} {e : ℕ → Tile → Test}

theorem inner_sum_cells (hx : TileExpansion P h b L M e) (hB : VacuumForm B)
    (N : ℕ) (hN : M+5 ≤ N) (R : ℕ) :
    ∀ᶠ S in atTop, B (h R) (chargeSequence S) =
      (∑ i ∈ tileBox (L*(R+1)), tileWeight b R i) * B P (chargeSequence N) +
        ∑ i ∈ tileBox (L*(R+1)), B (e R i) (chargeSequence N) := by
  let I := tileBox (L*(R+1))
  have cell : ∀ᶠ S in atTop, ∀ i ∈ I,
      B (chargeShift (tileSite i) (tileWeight b R i • P + e R i)) (chargeSequence S) =
        tileWeight b R i * B P (chargeSequence N) + B (e R i) (chargeSequence N) := by
    refine (eventually_all_finset I).mpr fun i hi => ?_
    filter_upwards [hB.translated_cell N hN hx.baseReal hx.baseSupport i,
      hB.translated_cell N hN (hx.real R i hi) (hx.support R i hi) i] with S hP he
    have hs : chargeShift (tileSite i) (tileWeight b R i • P + e R i) =
        tileWeight b R i • chargeShift (tileSite i) P + chargeShift (tileSite i) (e R i) := by
      ext x
      rfl
    rw [hs,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hP,he]
  filter_upwards [cell] with S hS
  rw [hx.sum R,map_sum,LinearMap.sum_apply,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hS

end
end Paper.TileExpansion
