import XuGap.SeaRate
import XuGap.SeaDisplay

/-!
# Rates of the primitive budgets and of the full variation

The finite set of incidence labels stays fixed. Neither the gauge
sample space nor the size of its finite spectrum occurs in the
hypotheses of this scalar implication.
-/

noncomputable section
open Filter Topology XuGap.Measured.Window
open scoped BigOperators
namespace XuGap.Measured.Sea

structure Scales (θ : ℝ) (p : ℕ → Sizes) (m : ℕ → ℝ) : Prop where
  exponent : 0 < θ
  rows : Rapid θ (fun k => (p k).A^2)
  inverse : Controlled θ (fun k => (m k)⁻¹ * (p k).A^2)
  contacts : Controlled θ (fun k => (p k).C)
  ceiling : Controlled θ (fun k => (p k).L)
  high : Controlled θ (fun k => (p k).γ⁻¹ * (p k).A^2)
  shrink : Tendsto (fun k => (p k).δ) atTop (𝓝 0)

variable {θ : ℝ} {p : ℕ → Sizes} {m : ℕ → ℝ} (h : Scales θ p m)
    {I : Type} [Fintype I]
include h

theorem Scales.normal : Controlled θ (fun k => (p k).M) :=
  controlled_max_one h.exponent h.high
    (fun k => mul_nonneg (inv_nonneg.mpr (p k).scale.le) (sq_nonneg _))

theorem Scales.word (d : ℕ) :
    Controlled θ (fun k => price ((m k)⁻¹ * (p k).A^2 + (p k).C) d) :=
  price_control h.exponent (h.inverse.add h.contacts h.exponent) d

theorem Scales.delay : ∀ᶠ k in atTop, (p k).δ ≤ 1 :=
  h.shrink.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))

theorem Scales.budget (u : I → ℕ → ℝ) (hu : ∀ i, Rapid θ (u i)) :
    Rapid θ (fun k => (p k).factor *
      ∑ i, (√(u i k / m k) + ((p k).A+(p k).R))) := by
  have ha := rapid_touch (fun k => ⟨(p k).reference,(p k).nested⟩) h.rows
  have hb := rapid_sum Finset.univ
    (fun i k => (p k).A * √(u i k / m k) + (p k).A * ((p k).A+(p k).R))
    (fun i => (rapid_endpoint (fun k => (p k).radius) h.inverse (hu i)).add ha)
  have hc := ((controlled_const h.exponent 2).mul h.ceiling).rapid_mul hb
  simpa only [Sizes.factor,mul_assoc,Finset.mul_sum,mul_add] using hc

#print axioms XuGap.Measured.Sea.Scales
#print axioms XuGap.Measured.Sea.Scales.normal
#print axioms XuGap.Measured.Sea.Scales.word
#print axioms XuGap.Measured.Sea.Scales.delay
#print axioms XuGap.Measured.Sea.Scales.budget

end XuGap.Measured.Sea
