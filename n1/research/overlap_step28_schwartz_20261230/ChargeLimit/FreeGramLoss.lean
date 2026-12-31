import ChargeLimit.FreeGramSource
import ChargeLimit.FixedPeriod

/-! Per-period constants can be absorbed before choosing a diagonal, at the cost of an arbitrarily small loss in the power. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

variable {d : ℕ → ℝ} {ζ : Stage → ℝ} {η : ℝ} {y : Stage → ℂ}

theorem ratios (h : F.grid.FixedPeriods d ζ κ) (hb : 0 < F.base) :
    ∀ᶠ i in atTop, Tendsto (fun j => F.M (i,j)) atTop atTop := by
  filter_upwards [h.good,h.spacing] with i hi ha
  have ht : Tendsto (fun j => F.grid.a (i,j)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,hi.mono fun _ hu => hu.1⟩
  simp only [Flow.M,div_eq_mul_inv]
  exact tendsto_const_nhds.pos_mul_atTop hb (tendsto_inv_nhdsGT_zero.comp ht)

theorem Decay.uniform (h : Decay F δ ε y) (hp : F.grid.FixedPeriods d ζ κ)
    (hb : 0 < F.base) (hη : 0 < η) :
    ∀ᶠ x in nested, ‖y x‖ ≤ F.M x ^ (-2+4*δ+2*ε+η) := by
  apply nested_iff.mpr
  filter_upwards [h,ratios hp hb] with i hi hm
  obtain ⟨C,_,hc⟩ := hi
  filter_upwards [hc,hm.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop hη).comp hm).eventually (eventually_ge_atTop C)] with j hj hx hu
  rw [Real.rpow_add hx,mul_comm]
  exact hj.trans (mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos hx _).le)

theorem Growth.uniform (h : Growth F g α δ) (hp : F.grid.FixedPeriods d ζ κ)
    (hb : 0 < F.base) (hη : 0 < η) :
    ∀ᶠ x in nested, F.M x ^ (1-4*δ-η) ≤ ‖F.rawPair g α x‖ := by
  apply nested_iff.mpr
  filter_upwards [h,ratios hp hb] with i hi hm
  obtain ⟨K,hK,hk⟩ := hi
  filter_upwards [hk,hm.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_neg_atTop hη).comp hm).eventually (ge_mem_nhds hK)]
    with j hj hx hu
  rw [sub_eq_add_neg (1-4*δ),Real.rpow_add hx,mul_comm]
  exact (mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos hx _).le).trans hj

end ChargeLimit.FreeGram
