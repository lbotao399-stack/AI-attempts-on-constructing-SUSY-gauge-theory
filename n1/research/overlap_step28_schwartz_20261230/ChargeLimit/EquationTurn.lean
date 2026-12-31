import ChargeLimit.CloverSmooth
import Paper.Supervariation

/-! Both rooted Haar directions. For the negative direction we turn
the inverse link on the left and keep its spin sign separate. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

abbrev Edge (N : ℕ+) := Lattice N × Fin 4

def mirror (r : Bool) (U : GaugeField N) : GaugeField N :=
  if r then U⁻¹ else U

@[simp] lemma mirror_twice (r : Bool) (U : GaugeField N) :
    mirror r (mirror r U) = U := by cases r <;> simp [mirror]

lemma mirror_cont (r : Bool) : Continuous (mirror (N:=N) r) := by
  cases r
  · exact continuous_id
  exact continuous_id.inv

lemma haar_right : haar.IsMulRightInvariant := by
  constructor
  intro g
  haveI : IsProbabilityMeasure (haar.map (· * g)) :=
    Measure.isProbabilityMeasure_map (continuous_mul_const g).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

lemma haar_inv : haar.IsInvInvariant := by
  haveI := haar_right
  haveI : IsProbabilityMeasure haar.inv :=
    Measure.isProbabilityMeasure_map (continuous_inv (G:=SU2)).aemeasurable
  haveI := Measure.isHaarMeasure_of_isCompact_nonempty_interior haar.inv Set.univ
    isCompact_univ (by simp) (by simp) (measure_ne_top _ _)
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

lemma mirror_haar (r : Bool) :
    MeasurePreserving (mirror r) (gaugeMeasure N) (gaugeMeasure N) := by
  cases r
  · exact MeasurePreserving.id _
  haveI := haar_inv
  unfold gaugeMeasure
  exact measurePreserving_pi (fun _ : Edge N => haar) (fun _ => haar)
    (fun _ => Measure.measurePreserving_inv haar)

lemma mirror_smooth {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : GaugeField N → V} (hf : Smooth f) (r : Bool) :
    Smooth (fun U => f (mirror r U)) := by
  cases r
  · exact hf
  intro φ
  obtain ⟨Ψ,s,h⟩ := hf φ
  have hs : ContDiff ℝ 1 (fun M : Clover.Links N => fun j => star (M j)) :=
    contDiff_pi.mpr fun j => Clover.conjugate_smooth.comp (contDiff_apply _ _ _)
  exact ⟨_,s.comp hs,fun U => h _⟩

def turn (r : Bool) (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField N) :
    GaugeField N := mirror r (turnLink e a t (mirror r U))

@[simp] lemma turn_zero (r : Bool) (e : Edge N) (a : Fin 3) (U : GaugeField N) :
    turn r e a 0 U = U := by simp [turn,turnLink_zero]

lemma turn_add (r : Bool) (e : Edge N) (a : Fin 3) (s t : ℝ) (U : GaugeField N) :
    turn r e a (s+t) U = turn r e a s (turn r e a t U) := by
  simp only [turn,turnLink_add,mirror_twice]

lemma turn_cont (r : Bool) (e : Edge N) (a : Fin 3) (U : GaugeField N) :
    Continuous (fun t => turn r e a t U) :=
  (mirror_cont r).comp (turnLink_path _ _ _)

lemma right (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField N) :
    turn true e a t U = Function.update U e (U e * (arc a t)⁻¹) := by
  funext l
  by_cases h : l = e <;> simp [turn,mirror,turnLink,h,_root_.mul_inv_rev]

theorem haar_slope (r : Bool) (e : Edge N) (a : Fin 3)
    {f g : GaugeField N → ℂ} (hf : Tame f) (hg : Tame g)
    (d : ∀ U, HasDerivAt (fun t => f (turn r e a t U)) (g U) 0) :
    ∫ U, g U ∂gaugeMeasure N = 0 := by
  obtain ⟨mf,C,hC⟩ := tame_scalar hf
  obtain ⟨mg,D,hD⟩ := tame_scalar hg
  have m := (mirror_haar (N:=N) r).measurable
  have k : MeasurableEmbedding (mirror (N:=N) r) :=
    (MeasurableEquiv.mk ⟨mirror r,mirror r,mirror_twice r,mirror_twice r⟩ m m).measurableEmbedding
  rw [← (mirror_haar r).integral_comp k]
  refine integral_slope e a (mf.comp m) ⟨C,fun U => hC _⟩
    (mg.comp m) ⟨D,fun U => hD _⟩ fun U => ?_
  simpa only [turn,mirror_twice,Function.comp_apply] using d (mirror r U)

end ChargeLimit.Equation
