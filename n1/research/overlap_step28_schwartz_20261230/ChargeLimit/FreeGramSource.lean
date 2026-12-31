import ChargeLimit.FreeGramGrowth

/-! One scalar deletion estimate suffices. Dependence of the fine-cutoff threshold and both constants on the chosen period is allowed. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

variable {b d y : Stage → ℂ}

def Decay (F : Flow) (δ ε : ℝ) (y : Stage → ℂ) :=
  ∀ᶠ i in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ‖y (i,j)‖ ≤ C * (F.M (i,j)) ^ (-2+4*δ+2*ε)

structure Sources (F : Flow) (g : Test) (α : Fin 4) (ε : ℝ) (y b d : Stage → ℂ) : Prop where
  split : ∀ᶠ x in nested, b x = y x * F.rawPair g α x + d x
  small : ∀ᶠ i in atTop, ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
    ‖b (i,j)‖ + ‖d (i,j)‖ ≤ K * (F.M (i,j)) ^ (-1+2*ε)

theorem Growth.eliminate (h : Growth F g α δ) (hv : ∀ᶠ x in nested, F.Valid x)
    (hs : Sources F g α ε y b d) : Decay F δ ε y := by
  filter_upwards [h,nested_iff.mp hv,nested_iff.mp hs.split,hs.small] with i hi hv' he hk
  obtain ⟨κ,hκ,ht⟩ := hi
  obtain ⟨K,hK,hu⟩ := hk
  refine ⟨K/κ,div_pos hK hκ,?_⟩
  filter_upwards [hv',he,hu,ht] with j hj hb hbd hr
  exact upper_power hj.ratio hκ hr hb hbd

theorem step25 {f : Test} (hg : Near g (1/24)) (h : Close F f g α z) (hc : Columns F δ)
    (hs : Sources F f α ε y b d) : Growth F f α δ ∧ Decay F δ ε y := by
  have hh := (h.signal hg).growth hc
  exact ⟨hh,hh.eliminate hc.valid hs⟩

end ChargeLimit.FreeGram
