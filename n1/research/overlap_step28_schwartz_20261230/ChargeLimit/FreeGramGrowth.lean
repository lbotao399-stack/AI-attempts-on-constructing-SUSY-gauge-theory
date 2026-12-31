import ChargeLimit.FreeGramFlow

/-! Transfer of the bound to the slot-normalized pair after the period has been fixed. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

def Signal (F : Flow) (g : Test) (α : Fin 4) :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ x in nested, κ ≤ ‖F.value g α x‖

def Growth (F : Flow) (g : Test) (α : Fin 4) (δ : ℝ) :=
  ∀ᶠ i in atTop, ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
    K * (F.M (i,j)) ^ (1-4*δ) ≤ ‖F.rawPair g α (i,j)‖

theorem Signal.growth (h : Signal F g α) (hc : Columns F δ) : Growth F g α δ := by
  obtain ⟨κ,hk,hs⟩ := h
  filter_upwards [nested_iff.mp hc.valid,nested_iff.mp hs,hc.bound] with i hv hb hi
  obtain ⟨C,hC,hh⟩ := hi
  refine ⟨κ/C^2,by positivity,?_⟩
  filter_upwards [hv,hb,hh] with j hj hn hu
  rw [hj.value_eq hc.cutoff] at hn
  exact lower_power hj.ratio hC (hu α).1 (hu α).2 hn

def Close (F : Flow) (f g : Test) (α : Fin 4) (z : ℂ) :=
  ∀ᶠ x in nested, ‖z * F.value f α x - reading g (unitSpin α)‖ ≤ 12

lemma unit_lower (hg : Near g (1/24)) (α : Fin 4) :
    24 ≤ ‖reading g (unitSpin α)‖ := by
  have h := lower (estimate hg) (vector (unitSpin α))
  rw [vector_energy,unit_energy,mul_one] at h
  exact h.trans (Complex.re_le_norm _)

theorem Close.signal {f : Test} (h : Close F f g α z) (hg : Near g (1/24)) :
    Signal F f α := by
  have hh : ∀ᶠ x in nested, 12 ≤ ‖z‖ * ‖F.value f α x‖ := by
    filter_upwards [h] with x hx
    rw [← norm_mul]
    have ht := norm_sub_norm_le (reading g (unitSpin α)) (z * F.value f α x)
    rw [norm_sub_rev] at ht
    linarith [unit_lower hg α]
  have hz : 0 < ‖z‖ := by
    obtain ⟨x,hx⟩ := hh.exists
    by_contra! hn
    exact (show (0:ℝ) < 12 by norm_num).not_ge (hx.trans
      (mul_nonpos_of_nonpos_of_nonneg hn (norm_nonneg _)))
  exact ⟨12 / ‖z‖,by positivity,hh.mono fun x hx => (div_le_iff₀' hz).mpr hx⟩

end ChargeLimit.FreeGram
