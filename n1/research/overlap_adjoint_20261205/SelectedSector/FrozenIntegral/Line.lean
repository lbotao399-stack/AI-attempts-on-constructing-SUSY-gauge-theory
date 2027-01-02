import FrozenIntegral.Turn

/-! Regularity at the translated field gives the actual derivative along the line, including the other link turns in their original order. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (turn regular successive)
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {U : Ω → Config m → ℂ}

theorem line {H : Fin (n+1) → Link m → Fin 3 → ℝ} {f : Config m → ℂ} {s : ℝ}
    (r : regular 1 f H (turn 1 (H 0) s V)) :
    HasDerivAt (fun t => successive 1 f (Fin.tail H) (turn 1 (H 0) t V))
      (successive 1 f H (turn 1 (H 0) s V)) s := by
  rw [regular] at r
  rw [successive]
  have d := r.1.hasDerivAt
  have p := HasDerivAt.comp_sub_const s s (show HasDerivAt
      (fun r => successive 1 f (Fin.tail H) (turn 1 (H 0) r (turn 1 (H 0) s V)))
      (deriv (fun r => successive 1 f (Fin.tail H) (turn 1 (H 0) r (turn 1 (H 0) s V))) 0)
      (s-s) by rw [sub_self]; exact d)
  simpa only [← turn_add,sub_add_cancel] using p

theorem measured_derivative {g : ℝ → Ω → ℂ} {g' : Ω → ℂ}
    (v : ∀ᶠ s in 𝓝 (0:ℝ), Measurable (g s))
    (p : ∀ ω, HasDerivAt (fun t => g t ω) (g' ω) 0) :
    Measurable g' := by
  classical
  let f := fun t : ℝ => if Measurable (g t) then fun ω => t⁻¹ • (g t ω - g 0 ω)
    else fun _ => (0 : ℂ)
  apply measurable_of_tendsto_metrizable' (f := f) (𝓝[≠] (0:ℝ))
  · intro t
    dsimp [f]
    split
    · rename_i h
      exact (h.sub v.self_of_nhds).const_smul (t⁻¹)
    · exact measurable_const
  · apply tendsto_pi_nhds.mpr
    intro ω
    refine (hasDerivAt_iff_tendsto_slope_zero.mp (p ω)).congr' ?_
    filter_upwards [v.filter_mono nhdsWithin_le_nhds] with t ht
    simp only [f,if_pos ht,zero_add]

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.line
#print axioms XuGap.FrozenIntegral.measured_derivative
