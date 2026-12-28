import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Data.Complex.Basic

open Filter Topology MeasureTheory
open scoped ENNReal

namespace XuGap

theorem actualSectorSquare_of_projected_residual {Λ ι H : Type*}
    [MeasurableSpace Λ] {μ : Measure Λ} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (E : H →L[ℂ] Lp ℂ 2 μ) (Ω : H) (ξ : ℂ) (z : Λ → ℂ)
    (hz : MemLp (fun a => z a ^ 2) 2 μ) (hc : MemLp (fun _ : Λ => ξ) 2 μ)
    (A Q : ι → H)
    (h : Tendsto (fun n => A n - ξ • Ω - Q n) l (𝓝 0))
    (hA : ∀ᶠ n in l, E (A n) = hz.toLp (fun a => z a ^ 2))
    (hQ : ∀ᶠ n in l, E (Q n) = 0)
    (hΩ : E (ξ • Ω) = hc.toLp (fun _ : Λ => ξ)) :
    ∀ᵐ a ∂μ, z a ^ 2 = ξ := by
  have e := (E.continuous.tendsto (0 : H)).comp h
  have g : Tendsto
      (fun _ : ι => hz.toLp (fun a => z a ^ 2) - hc.toLp (fun _ : Λ => ξ))
      l (𝓝 0) := by
    rw [map_zero] at e
    apply e.congr'
    filter_upwards [hA,hQ] with n ha hq
    simp only [Function.comp_apply,map_sub,ha,hq,hΩ,sub_zero]
  have z0 : hz.toLp (fun a => z a ^ 2) - hc.toLp (fun _ : Λ => ξ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds g
  have z1 := sub_eq_zero.mp z0
  have z2 : (hz.toLp (fun a => z a ^ 2) : Λ → ℂ) =ᵐ[μ] (fun _ => ξ) := by
    rw [z1]
    exact hc.coeFn_toLp
  exact hz.coeFn_toLp.symm.trans z2

#print axioms XuGap.actualSectorSquare_of_projected_residual

end XuGap
