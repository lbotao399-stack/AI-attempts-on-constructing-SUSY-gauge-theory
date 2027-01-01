import ChargeLimit.TurnEstimate

/-! Analytic continuation of the real orthogonality equation, with transpose on the complex slice. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

lemma real_sum (g : SU2) (a : Fin 3) : ∑ b, adjoint g b a ^ 2 = 1 := by
  have he := Matrix.mem_unitaryGroup_iff'.mp (adjoint_unitary g)
  have h := congrArg (fun M : Color => M a a) he
  change (star (adjoint g) * adjoint g) a a = _ at h
  rw [Matrix.mul_apply] at h
  simpa only [Matrix.star_apply,adjoint_real,Matrix.one_apply_eq,sq] using h

lemma real_punctured :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Complex.ofReal_ne_zero.mpr ht

lemma orthogonal (v : Vec) (z : ℂ) (a : Fin 3) :
    ∑ b, color (ray v z) b a ^ 2 = 1 := by
  let f := fun z => ∑ b, color (ray v z) b a ^ 2
  have hd : Differentiable ℂ f :=
    Differentiable.fun_sum (fun b _ => ((diff_color b a).comp (diff_ray v)).pow 2)
  have he : ∃ᶠ w in 𝓝[≠] (0:ℂ), f w = 1 := by
    refine real_punctured.frequently (Frequently.of_forall fun t => ?_)
    simp only [f,real_color,real_sum]
  have hf : f = fun _ => 1 := (hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    analyticOnNhd_const he
  exact congrFun hf z

end ChargeLimit.ComplexLink
