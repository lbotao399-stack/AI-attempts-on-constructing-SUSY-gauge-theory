import TargetReconstruction.FluxInputs.EndsCut

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

/-- The averaging cube has side comparable to the tenth power of the auxiliary length. -/
def side (R : ℕ) := ⌈len R ^ 10⌉₊

/-- The averaging cube is nonempty. -/
theorem side_one (R : ℕ) : 1 ≤ side R := by
  exact Nat.ceil_pos.mpr (pow_pos (len_pos _) _)

/-- The side length is bounded above by twice the unrounded length. -/
theorem side_upper (R : ℕ) : (side R : ℝ) ≤ 2 * len R ^ 10 := by
  have a := Nat.ceil_lt_add_one (pow_nonneg (len_pos R).le 10)
  unfold side
  linarith [one_le_pow₀ (len_one R) (n := 10)]

/-- Every lattice shift is eventually covered by the physical radius. -/
theorem side_le : ∀ᶠ R in atTop, (side R : ℝ) ≤ rad R := by
  filter_upwards [len_top.eventually (eventually_ge_atTop 2)] with R h
  rw [← len_pow]
  calc
    _ ≤ 2 * len R ^ 10 := side_upper _
    _ ≤ len R * len R ^ 10 := by gcongr
    _ = len R ^ 11 := by ring
    _ ≤ _ := pow_le_pow_right₀ (len_one R) (by decide)

/-- The shift error tends to zero after squaring. -/
theorem shift_lim :
    Tendsto (fun R => (side R : ℝ)^2 / rad R) atTop (𝓝 0) := by
  have h : Tendsto (fun R => 4 / len R ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun R => le_self_pow₀ (len_one R) (by decide : 4 ≠ 0)) len_top)
  refine squeeze_zero (fun R => div_nonneg (sq_nonneg _) (rad_pos R).le) (fun R => ?_) h
  rw [← len_pow]
  have hp := len_pos R
  calc
    _ ≤ (2 * len R ^ 10)^2 / len R ^ 24 := by gcongr; exact side_upper _
    _ = _ := by field_simp; ring

/-- The averaging factor times the squared current growth tends to zero. -/
theorem mean_lim :
    Tendsto (fun R => (2 * len R / side R)^3 * rad R) atTop (𝓝 0) := by
  have h : Tendsto (fun R => 8 / len R ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun R => le_self_pow₀ (len_one R) (by decide : 3 ≠ 0)) len_top)
  refine squeeze_zero (fun R => ?_) (fun R => ?_) h
  · have hp := len_pos R
    have hr := rad_pos R
    positivity
  rw [← len_pow]
  have hp := len_pos R
  calc
    _ ≤ (2 * len R / len R ^ 10)^3 * len R ^ 24 := by
      gcongr
      exact Nat.le_ceil _
    _ = _ := by field_simp; ring

/-- A sequence whose squared norm tends to zero tends to zero. -/
theorem sq_lim {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (h : Tendsto (fun R => ‖f R‖ ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.sqrt_sq] using h.sqrt

end
end TargetReconstruction.Flux.Ends
