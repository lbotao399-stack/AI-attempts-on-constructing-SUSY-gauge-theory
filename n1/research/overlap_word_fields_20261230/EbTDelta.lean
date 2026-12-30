import EbDError
import EbCHeat

/-! Uniform convergence on a convergent sequence of arguments. The
difference quotients need no graph estimate on those moving arguments. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction ChiralValues WordShift SlabCoefficients
namespace SlabTrace
variable {T : Theory} {h : ℕ → ℝ≥0}

def quotient (B : T.U.BorelCalculus) (s h : ℝ≥0) : T.H →L[ℂ] T.H :=
  ((h : ℝ) : ℂ)⁻¹ • (B.read (heat s) * (1 - B.read (heat h)))

theorem quotient_apply (B : T.U.BorelCalculus) (s h : ℝ≥0) (v : T.H) :
    quotient B s h v = ((h : ℝ) : ℂ)⁻¹ • B.read (heat s) (v - B.read (heat h) v) := by
  rw [quotient,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]

theorem derivative (B : T.U.BorelCalculus) (v : T.U.smooth)
    (d : ∀ n, 0 < h n) (a : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((h n : ℝ) : ℂ)⁻¹ • ((v : T.H) - B.read (heat (h n)) v))
      atTop (𝓝 (T.U.P 0 v : T.H)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z := a.mul_const ‖(T.U.energy 2 v : T.H)‖
  rw [zero_mul] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) z
  have e := WordShift.error B (h n) (d n) v
  rw [PoincareRep.energy,pow_one,LinearMap.add_apply,Module.End.one_apply,
    Submodule.coe_add,add_sub_add_left_eq_sub] at e
  exact e

theorem moving (B : T.U.BorelCalculus) {s : ℝ≥0} (u : 0 < s)
    (d : ∀ n, 0 < h n) (a : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0))
    {z : ℕ → T.H} {v : T.U.smooth} (p : Tendsto z atTop (𝓝 (v : T.H))) :
    Tendsto (fun n => quotient B s (h n) (z n)) atTop
      (𝓝 (B.read (heat s) (T.U.P 0 v))) := by
  have f : Tendsto (fun n => quotient B s (h n) (z n - v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have e := (tendsto_iff_norm_sub_tendsto_zero.mp p).const_mul (s : ℝ)⁻¹
    rw [mul_zero] at e
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) e
    rw [quotient_apply]
    exact heat_difference B u (d n) _
  have g : Tendsto (fun n => quotient B s (h n) v) atTop
      (𝓝 (B.read (heat s) (T.U.P 0 v))) := by
    have y := ((B.read (heat s)).continuous.tendsto _).comp (derivative B v d a)
    simpa only [Function.comp_def,map_smul,quotient_apply] using y
  simpa only [map_sub,sub_add_cancel,zero_add] using f.add g

#print axioms SlabTrace.quotient
#print axioms SlabTrace.quotient_apply
#print axioms SlabTrace.derivative
#print axioms SlabTrace.moving
end SlabTrace
