import VirClaim

/-!
# Conjugating the argument and the value preserves complex differentiability
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem reflect {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f (conj z)) :
    DifferentiableAt ℂ (fun w => conj (f (conj w))) z := by
  have k : Tendsto (fun w : ℂ => conj w) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_conj.tendsto _).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun e => hw ((starRingEnd ℂ).injective e)
  apply HasDerivAt.differentiableAt (f' := conj (deriv f (conj z)))
  apply hasDerivAt_iff_tendsto_slope.mpr
  have a := (continuous_conj.tendsto _).comp
    ((hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).comp k)
  apply a.congr
  intro w
  simp only [Function.comp_apply,slope_def_field,map_div₀,map_sub,starRingEnd_self_apply]

theorem left {r : ℝ} {F : ℂ → H} (d : DifferentiableOn ℂ F (ball 0 r)) (v : H) :
    DifferentiableOn ℂ (fun z => ⟪F (conj z),v⟫_ℂ) (ball 0 r) := by
  intro z h
  have k : conj z ∈ ball (0:ℂ) r := by simpa [mem_ball_zero_iff] using h
  have a : DifferentiableAt ℂ (fun y => ⟪v,F y⟫_ℂ) (conj z) :=
    ((innerSL ℂ v).differentiable _).comp _ (d.differentiableAt (isOpen_ball.mem_nhds k))
  simpa only [inner_conj_symm] using
    (reflect a).differentiableWithinAt (s := ball 0 r)

#print axioms VirtualRotation.reflect
#print axioms VirtualRotation.left
end VirtualRotation
