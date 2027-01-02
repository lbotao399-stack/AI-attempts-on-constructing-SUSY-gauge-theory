import HiddenColumn
import MeshPath

/-! # Testing the exact flow radius and bare trace action -/
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.CF.Cube YM.CF.Vale YM.CF.Thera
open Filter ConnectedCutoff
open scoped Topology
noncomputable section

theorem hidden_temp {x : ℝ} (hx : 0 ≤ x) : Pressure.temp x = scaleRadius x := by
  rw [Pressure.temp,scaleRadius,Real.sqrt_eq_rpow,Real.rpow_neg hx]

theorem hidden_flow_separation (m B L : Side) (hL : 1 < L.val)
    {w : SU2 → ℝ} (hw : IsCutoff w) {x : ℝ} (hx : 0 ≤ x)
    (β : ℕ → ℝ) (hb : ∀ᶠ j in atTop, matchedX (hat L x j) (β j))
    (b : ℕ → ℝ) (D : RG.Clip) :
    Tendsto (fun j : ℕ =>
        hiddenCollarRatio (cell m B L j) 0
          (actionCutoff (Pressure.temp (hat L x j)) (b j) (flowAction D))
          (Pressure.temp (hat L x j)) -
        hiddenCollarRatio (cell m B L j) (β j) w (Pressure.temp (hat L x j))) atTop (𝓝 1) := by
  have hp : 0 < billX L := mul_pos (Gauge.slopeConstant_pos yet_one)
    (Real.log_pos (by exact_mod_cast hL))
  have hβ : ∀ᶠ j : ℕ in atTop, 0 ≤ β j ∧ β j ≤ 2 * (x + j * billX L) := by
    filter_upwards [hb] with j h
    exact ⟨(div_nonneg (hx.trans (crown L x j)) (by norm_num : (0:ℝ) ≤ 2)).trans h.1,h.2⟩
  have eq (j : ℕ) : cell m B L j = CSide m B * L ^ j := by
    unfold cell mesh CSide More
    ac_rfl
  refine (hiddenCollarRatio_separation hw (CSide m B) L hL hx hp hβ b
    (fun _ => flowAction D) (fun _ => flowAction_smooth D)).congr' ?_
  refine Eventually.of_forall fun j => ?_
  dsimp only
  rw [eq,hidden_temp (hx.trans (crown L x j))] <;> rfl

end
end Paper.Occupied
