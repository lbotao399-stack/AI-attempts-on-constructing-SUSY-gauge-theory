import Regularity.Joint
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The integral of a periodic directional derivative on the half-open cell
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability


open XuGap.NativePTransitions947 (shiftVec)

theorem factors {f : Vec → ℂ} (p : ∀ x i, f (x+e i) = f x) (x : Vec) :
    f (unwrap (wrap x)) = f x := by
  let k : Shift := fun i => -⌊x i⌋
  have b : unwrap (wrap (shiftVec k x)) = shiftVec k x := by
    funext i
    have d : shiftVec k x i ∈ Set.Ico (0:ℝ) (0+1) := by
      rw [zero_add]
      exact floor_cell x i (Set.mem_univ _)
    exact congrArg Subtype.val
      ((AddCircle.measurableEquivIco (1:ℝ) 0).apply_symm_apply ⟨shiftVec k x i,d⟩)
  rw [lattice_period wrap_axis k x] at b
  rw [b,lattice_period p k x]

theorem mean_shift {f : Vec → ℂ} (p : ∀ x i, f (x+e i) = f x) (c : Continuous f) (y : Vec) :
    (∫ x, f (x+y) ∂unitMeasure) = ∫ x, f x ∂unitMeasure := by
  have t : Continuous (fun x => f (x+y)) := c.comp (continuous_id.add continuous_const)
  rw [←unwrap_preserves.map_eq,integral_map unwrap_preserves.aemeasurable
    t.aestronglyMeasurable,integral_map unwrap_preserves.aemeasurable c.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_add_right_eq_self (μ:=volume) (f ∘ unwrap) (wrap y))
  apply integral_congr_ae
  filter_upwards with z
  have b : wrap (unwrap z + y) = z + wrap y := by
    change wrap (unwrap z) + wrap y = _
    rw [wrap_unwrap]
  rw [Function.comp_apply,←b,factors p]

theorem on_cell {E : Type*} [NormedAddCommGroup E] {f : Vec → E} (h : Continuous f) :
    Integrable f unitMeasure := by
  obtain ⟨c,b⟩ := (isCompact_Icc (a:=(0:Vec)) (b:=1)).exists_bound_of_continuousOn h.continuousOn
  refine (integrable_const c).mono' h.aestronglyMeasurable ?_
  filter_upwards [ae_cell] with x hx
  exact b x (in_box hx)

theorem derivative_zero {f : Vec → ℂ} (p : ∀ x i, f (x+e i) = f x) (h : ContDiff ℝ ∞ f)
    (i : Fin 4) : (∫ x, fderiv ℝ f x (e i) ∂unitMeasure) = 0 := by
  let a (t : ℝ) (x : Vec) := f (x+t • e i)
  let b (t : ℝ) (x : Vec) := fderiv ℝ f (x+t • e i) (e i)
  have da (x : Vec) (t : ℝ) : HasDerivAt (fun s => a s x) (b t x) t := by
    have m : HasDerivAt (fun s : ℝ => x+s • e i) (e i) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (e i)).const_add x
    exact ((contDiff_infty_iff_fderiv.mp h).1 _).hasFDerivAt.comp_hasDerivAt t m
  have ca (t) : Continuous (a t) := h.continuous.comp (continuous_id.add continuous_const)
  have cb : Continuous (fun y : ℝ × Vec => b y.1 y.2) :=
    ((contDiff_infty_iff_fderiv.mp h).2.continuous.comp
      (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply continuous_const
  obtain ⟨K,z⟩ := ((isCompact_closedBall (0:ℝ) 1).prod
    (isCompact_Icc (a:=(0:Vec)) (b:=1))).exists_bound_of_continuousOn cb.continuousOn
  have g : ∀ᵐ x ∂unitMeasure, ∀ t ∈ Metric.ball (0:ℝ) 1, ‖b t x‖ ≤ K := by
    filter_upwards [ae_cell] with x hx t ht
    exact z (t,x) ⟨Metric.ball_subset_closedBall ht,in_box hx⟩
  have c : Continuous (b 0) := cb.comp (continuous_const.prodMk continuous_id)
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=a) (F':=b)
    (bound:=fun _ => K) one_pos (Eventually.of_forall fun t => (ca t).aestronglyMeasurable)
    (on_cell (ca 0)) c.aestronglyMeasurable g (integrable_const _)
    (Eventually.of_forall fun x t _ => da x t)).2
  have j : (fun t => ∫ x, a t x ∂unitMeasure) = fun _ => ∫ x, f x ∂unitMeasure :=
    funext fun t => mean_shift p h.continuous (t • e i)
  rw [j] at d
  simpa only [b,zero_smul,add_zero] using d.unique (hasDerivAt_const _ _)

#print axioms XuGap.MagneticGrid.Regularity.factors
#print axioms XuGap.MagneticGrid.Regularity.mean_shift
#print axioms XuGap.MagneticGrid.Regularity.on_cell
#print axioms XuGap.MagneticGrid.Regularity.derivative_zero

end XuGap.MagneticGrid.Regularity
