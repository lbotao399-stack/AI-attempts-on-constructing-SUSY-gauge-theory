import Su2Block.Fiber
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact product coordinates, followed by Fubini for arbitrary integrable fine coefficients. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem coordinates_haar (n : ℕ) :
    MeasurePreserving (coordinates n) (linkMeasure (n*3)) ((fiberHaar n).prod (linkMeasure n)) :=
  (shear_haar n).comp (separate_haar n)

theorem rebuild_haar (n : ℕ) : MeasurePreserving (coordinates n).symm
    ((fiberHaar n).prod (linkMeasure n)) (linkMeasure (n*3)) :=
  MeasurePreserving.symm _ (coordinates_haar n)

theorem rebuild_continuous (n : ℕ) : Continuous (coordinates n).symm := by
  refine continuous_pi fun i => ?_
  obtain ⟨a,rfl⟩ := (linkOrder n).surjective i
  rcases a with a | e
  · rw [free_order]
    change Continuous (fun z : Fiber n × Config n => rebuild z.2 z.1 a.val)
    simp_rw [rebuild_free]
    exact (continuous_apply a).comp continuous_fst
  rw [solved_order,solved]
  change Continuous (fun z : Fiber n × Config n => rebuild z.2 z.1 (piece e 2))
  simp_rw [rebuild_solved]
  exact (((continuous_apply (first e)).comp continuous_fst).mul
    ((continuous_apply (second e)).comp continuous_fst)).inv.mul
    ((continuous_apply e).comp continuous_snd)

def integrateFiber {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Config (n*3) → E) (V : Config n) : E :=
  ∫ w, F (rebuild V w) ∂fiberHaar n

theorem haar_formula {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Config (n*3) → E} (h : Integrable F (linkMeasure (n*3))) :
    Integrable (integrateFiber F) (linkMeasure n) ∧
    (∫ V, integrateFiber F V ∂linkMeasure n) = ∫ U, F U ∂linkMeasure (n*3) := by
  letI := links_probability n
  have hk := ((rebuild_haar n).integrable_comp h.aestronglyMeasurable).mpr h
  exact ⟨hk.integral_prod_right,(integral_prod_symm _ hk).symm.trans
    ((rebuild_haar n).integral_comp' F)⟩

theorem fiber_integrable {E : Type} [NormedAddCommGroup E]
    {F : Config (n*3) → E} (h : Continuous F) (V : Config n) :
    Integrable (fun w => F (rebuild V w)) (fiberHaar n) :=
  (h.comp ((rebuild_continuous n).comp
    (continuous_id.prodMk (continuous_const (y:=V))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem fiber_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Config (n*3) → E} (h : Continuous F) : Continuous (integrateFiber F) := by
  have hc : Continuous (Function.uncurry (fun V w => F (rebuild V w))) :=
    h.comp ((rebuild_continuous n).comp continuous_swap)
  simpa only [integrateFiber,Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ:=fiberHaar n) hc isCompact_univ

end XuGap.Su2Construction.Block
end
