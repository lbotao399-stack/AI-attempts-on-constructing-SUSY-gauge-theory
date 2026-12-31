import TargetShortDistance.WickPoint

/-! Free separated kernels in the Euclidean coordinates of the target. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

theorem len_time (t u : ℝ) (h : u < t) : ‖t • time - u • time‖ = t - u := by
  rw [← sub_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h.le)]
  simp [time]

theorem coord_time (t : ℝ) (i : Fin 4) : (t • time) i = if i = 3 then t else 0 := by
  simp [time]

theorem length_eq {x y : Space} (h : y 3 < x 3) : (‖x-y‖ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (fun e => h.ne (congrArg (fun z : Space => z 3) e.symm))))

/-- The (0,1) magnetic component. Its normalization is kept as a parameter. -/
def magneticK (b : ℂ) : Two := fun x y =>
  b * (1 - 2 * (((x 0 - y 0 : ℝ) : ℂ)^2 + ((x 1 - y 1 : ℝ) : ℂ)^2) /
    (‖x-y‖ : ℂ)^2) / (‖x-y‖ : ℂ)^4

theorem magnetic_axis (b : ℂ) : Axis (magneticK b) b 4 where
  smooth := by
    intro x y h
    have h₀ := length_eq h
    have co (i : Fin 4) : Continuous (fun z : Space × Space => z.1 i - z.2 i) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst).sub
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
    unfold magneticK
    apply ContinuousAt.div
    · apply continuousAt_const.mul
      apply continuousAt_const.sub
      apply ContinuousAt.div
      · exact continuousAt_const.mul
          (((Complex.continuous_ofReal.comp (co 0)).continuousAt.pow 2).add
           ((Complex.continuous_ofReal.comp (co 1)).continuousAt.pow 2))
      · fun_prop
      · exact pow_ne_zero 2 h₀
    · fun_prop
    · exact pow_ne_zero 4 h₀
  timeLaw := by
    intro t u h
    simp only [magneticK,coord_time,len_time t u h]
    norm_num [show (0 : Fin 4) ≠ 3 by decide,show (1 : Fin 4) ≠ 3 by decide]

end
end TargetReconstruction.ShortTest
