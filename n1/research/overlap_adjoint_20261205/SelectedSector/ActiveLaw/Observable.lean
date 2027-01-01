import ActiveLaw.Mass

/-! Transfer an arbitrary strongly measurable observable, including complex-valued insertions. Prove equivalence of integrability before stating the equality of Bochner integrals. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}
open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
open WindowLog (energy mean linear Inactive)
variable {I R : Type} [Fintype R] (W : Windows I G) (Y : Rows G R)
    {O : ActualPhysicalWindowResidual851.NativeWindowRoster G}
open ActualPhysicalWindowResidual851
open WindowLog (quadratic_sum row_ratio)
variable {w : G → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (W.active → ℝ) → F} (hf : StronglyMeasurable f)
    (b : Law W Y C w g) (c : C.PosDef) (hg : 0 < g)

include b c hg hf in
theorem integrable :
    Integrable (fun x => Real.exp (-squares W Y x / g^2) • f x) ↔
      Integrable (fun z => Real.exp (exponent W Y C w g z) • f (translate W w g z))
        (originalGaussianMeasure944 (active W.active C)⁻¹) := by
  have a : 0 < Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt C.det :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr c.det_pos)
  have h : Integrable f (volume.withDensity (weight W Y g)) ↔
      Integrable (fun z => (tilt W Y C w g z).toReal • f (translate W w g z))
        (originalGaussianMeasure944 (active W.active C)⁻¹) := by
    rw [b.2.2.2.2,integrable_smul_measure (ENNReal.ofReal_pos.mpr a).ne' ENNReal.ofReal_ne_top,
      integrable_map_measure hf.aestronglyMeasurable (translate_continuous W w g).measurable.aemeasurable,
      integrable_withDensity_iff_integrable_smul' b.2.2.1 (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  rw [integrable_withDensity_iff_integrable_smul' (weight_measurable W Y g)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [weight,tilt,ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

include b c hg hf in
theorem observable (h : Integrable (fun x => Real.exp (-squares W Y x / g^2) • f x)) :
    Integrable (fun z => Real.exp (exponent W Y C w g z) • f (translate W w g z))
      (originalGaussianMeasure944 (active W.active C)⁻¹) ∧
    (∫ x, Real.exp (-squares W Y x / g^2) • f x) =
      (Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt C.det) •
        ∫ z, Real.exp (exponent W Y C w g z) • f (translate W w g z)
          ∂originalGaussianMeasure944 (active W.active C)⁻¹ := by
  refine ⟨(integrable W Y hf b c hg).mp h,?_⟩
  have e : (∫ x, f x ∂volume.withDensity (weight W Y g)) =
      (Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt C.det) •
        ∫ z, (tilt W Y C w g z).toReal • f (translate W w g z)
          ∂originalGaussianMeasure944 (active W.active C)⁻¹ := by
    rw [b.2.2.2.2,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
      integral_map (translate_continuous W w g).measurable.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul b.2.2.1 (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [integral_withDensity_eq_integral_toReal_smul (weight_measurable W Y g)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at e
  simpa only [weight,tilt,ENNReal.toReal_ofReal (Real.exp_pos _).le] using e

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.integrable
#print axioms XuGap.ActiveLaw.observable
