import XuGap.PathVelocity

/-!
# Compact spectator integration

The bound can depend on the fixed regulator and the centre time.
The moving family needs no derivative or density in the spectator.
-/

noncomputable section
open Filter Topology MeasureTheory
namespace XuGap

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y] [SecondCountableTopology Y]

theorem path_integral_derivative (μ : Measure Y) [IsFiniteMeasure μ]
    {f : ℝ × Y → E} (h : ∀ q, PathC1 f q) (t : ℝ) :
    Integrable (fun y => pathSpeed f (t,y)) μ ∧
    HasDerivAt (fun s => ∫ y, f (s,y) ∂μ) (∫ y, pathSpeed f (t,y) ∂μ) t := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun q => (h q).value
  have hd : Continuous (pathSpeed f) := continuous_iff_continuousAt.mpr fun q => (h q).speed
  have hf' (u : ℝ) : Continuous fun y => f (u,y) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hd' : Continuous fun y => pathSpeed f (t,y) :=
    hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X := Y))).exists_bound_of_continuousOn
    hd.continuousOn
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t)
    (F := fun u y => f (u,y)) (F' := fun u y => pathSpeed f (u,y))
    (bound := fun _ => C) zero_lt_one
    (Eventually.of_forall fun u => (hf' u).aestronglyMeasurable)
    ((hf' t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hd'.aestronglyMeasurable ?_ (integrable_const C)
    (Eventually.of_forall fun y u _ => (h (u,y)).at_point)
  exact Eventually.of_forall fun y u hu =>
    hC (u,y) ⟨Metric.ball_subset_closedBall hu,Set.mem_univ y⟩

theorem invariant_path_zero (μ : Measure Y) [IsFiniteMeasure μ]
    {f : ℝ × Y → E} (h : ∀ q, PathC1 f q)
    {c : E} (hi : ∀ t : ℝ, (∫ y, f (t,y) ∂μ) = c) (t : ℝ) :
    (∫ y, pathSpeed f (t,y) ∂μ) = 0 :=
  (path_integral_derivative μ h t).2.unique
    ((hasDerivAt_const t c).congr_of_eventuallyEq (Eventually.of_forall hi))

theorem continuous_path_integral [CompactSpace X] [FirstCountableTopology X]
    (μ : Measure Y) [IsFiniteMeasure μ]
    {f : ℝ × X × Y → E} (h : Continuous f) :
    Continuous fun z : ℝ × X => ∫ y, f (z.1,z.2,y) ∂μ := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p.1 1).prod
    (isCompact_univ (X := X × Y))).exists_bound_of_continuousOn h.continuousOn
  refine continuousAt_of_dominated (F := fun z : ℝ × X => fun y => f (z.1,z.2,y))
    (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun z =>
      (h.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · have he : ∀ᶠ z : ℝ × X in 𝓝 p, z.1 ∈ Metric.closedBall p.1 1 :=
      continuousAt_fst.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)
    exact he.mono fun z hz => Eventually.of_forall fun y => hC (z.1,z.2,y) ⟨hz,Set.mem_univ _⟩
  · exact Eventually.of_forall fun y =>
      (h.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousAt

theorem pathC1_integral [CompactSpace X] [FirstCountableTopology X]
    (μ : Measure Y) [IsFiniteMeasure μ]
    {f : ℝ × X × Y → E} (h : ∀ q, PathC1 f q) :
    PathC1 (fun z : ℝ × X => ∫ y, f (z.1,z.2,y) ∂μ) p := by
  refine pathC1_of_near
    (continuous_path_integral μ (continuous_iff_continuousAt.mpr fun q => (h q).value)).continuousAt
    (continuous_path_integral μ (continuous_iff_continuousAt.mpr fun q => (h q).speed)).continuousAt ?_
  refine Eventually.of_forall fun q => (path_integral_derivative μ
    (f := fun z : ℝ × Y => f (z.1,q.2,z.2)) ?_ q.1).2
  intro z
  have hc : ContinuousAt (fun u : ℝ × Y => (u.1,q.2,u.2)) z :=
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt
  exact pathC1_of_near ((h _).value.comp hc) ((h _).speed.comp hc) (hc.eventually (h _).along)

end XuGap

#print axioms XuGap.path_integral_derivative
#print axioms XuGap.invariant_path_zero
#print axioms XuGap.continuous_path_integral
#print axioms XuGap.pathC1_integral
