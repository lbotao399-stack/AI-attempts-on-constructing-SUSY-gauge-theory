import XuGap.AxialTransform

/-!
# Joint measurability of the moving axial density

There are only four original vector-valued sections. Their linear
combinations are taken after the measurable change of momentum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}

theorem spinEval_continuous {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {P : Type} [TopologicalSpace P] {s : P → WeylPair} {a : P → Fin 2 → Y}
    (h : Continuous s) (g : ∀ i, Continuous fun p => a p i) :
    Continuous fun p => spinEval (s p) (a p) :=
  (((continuous_apply _).comp h).smul (g 0)).add (((continuous_apply _).comp h).smul (g 1))

theorem spinEval_measurable {P : Type} [MeasurableSpace P] {s : P → WeylPair}
    {a : P → Fin 2 → Y} (h : Measurable s)
    (g : ∀ i, StronglyMeasurable fun p => a p i) :
    StronglyMeasurable fun p => spinEval (s p) (a p) :=
  ((((measurable_pi_apply _).comp h).stronglyMeasurable).smul (g 0)).add
    ((((measurable_pi_apply _).comp h).stronglyMeasurable).smul (g 1))

variable (C : MultipletChart Z F) (D : SpectralCoordinates J μ Y C.vacuumScope)

theorem MultipletChart.axial_eval (k : Momentum) (v : WeylPair × WeylPair) :
    F.axialForm (C.amplitude D k) v.1 v.2 =
    spinEval v.1 (fun i => spinEval v.2 (fun j => C.amplitude D k (F.J i j))) := by
  simp only [PointMultiplet.axialForm,spinColumn,LinearMap.coe_mk,AddHom.coe_mk,spinEval,
    LinearMap.add_apply,LinearMap.smul_apply]

theorem MultipletChart.test_continuous (k : Momentum) :
    Continuous (axialWeight (fun p => F.axialForm (C.amplitude D p)) k) := by
  have h : Continuous fun v : WeylPair × WeylPair => F.axialForm (C.amplitude D k) v.1 v.2 := by
    simp_rw [C.axial_eval D]
    apply spinEval_continuous continuous_fst
    intro i
    exact spinEval_continuous continuous_snd fun _ => continuous_const
  exact h.norm.pow 2

theorem MultipletChart.test_measurable {P : Type} [MeasurableSpace P]
    {k : P → Momentum} {v : P → WeylPair × WeylPair} (hk : Measurable k)
    (hv : Measurable v) :
    Measurable fun x => axialWeight (fun p => F.axialForm (C.amplitude D p)) (k x) (v x) := by
  have h : StronglyMeasurable fun x => F.axialForm (C.amplitude D (k x)) (v x).1 (v x).2 := by
    simp_rw [C.axial_eval D]
    apply spinEval_measurable hv.fst
    intro i
    apply spinEval_measurable hv.snd
    intro j
    exact (C.amplitude_measurable D (F.J i j)).comp_measurable hk
  exact h.norm.measurable.pow_const 2

#print axioms XuGap.spinEval_continuous
#print axioms XuGap.spinEval_measurable
#print axioms XuGap.MultipletChart.axial_eval
#print axioms XuGap.MultipletChart.test_continuous
#print axioms XuGap.MultipletChart.test_measurable

end XuGap
