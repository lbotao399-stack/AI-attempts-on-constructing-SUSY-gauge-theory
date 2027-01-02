import ActiveLaw.Exact

/-! Compute the complete mass before testing arbitrary observables. Dividing by the active Jacobian and the original Gaussian normalization gives an exact finite expectation of the full ordered tilt. -/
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

theorem law_mass (b : Law W Y C w g) :
    (∫⁻ x, weight W Y g x) =
      ENNReal.ofReal (Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt C.det) *
        ∫⁻ z, tilt W Y C w g z ∂originalGaussianMeasure944 (active W.active C)⁻¹ := by
  have e := congrArg (fun ν : Measure (W.active → ℝ) => ν Set.univ) b.2.2.2.2
  simpa only [Measure.smul_apply,smul_eq_mul,Measure.map_apply
    (translate_continuous W w g).measurable MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] using e

variable (p : (fullSelectedGram W Y).PosDef) (c : C.PosDef) (hg : 0 < g)

include p hg in
theorem total :
    (∫⁻ x, weight W Y g x) = ENNReal.ofReal
      (Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt (fullSelectedGram W Y)⁻¹.det *
        Real.exp (-energy W Y (minimizer W Y)/g^2)) := by
  have b := exact_law W Y p hg
  letI : IsProbabilityMeasure (originalGaussianMeasure944
      (active W.active (fullSelectedGram W Y)⁻¹)⁻¹) := b.1
  rw [law_mass W Y b,constant_tilt W Y p,lintegral_const,measure_univ,mul_one,
    ← ENNReal.ofReal_mul (by positivity)]

include p c hg in
theorem expectation (b : Law W Y C w g) :
    (∫⁻ z, tilt W Y C w g z ∂originalGaussianMeasure944 (active W.active C)⁻¹) =
      ENNReal.ofReal (Real.sqrt (fullSelectedGram W Y)⁻¹.det / Real.sqrt C.det *
        Real.exp (-energy W Y (minimizer W Y)/g^2)) := by
  have e := (law_mass W Y b).symm.trans (total W Y p hg)
  have z : 0 < Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt C.det :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr c.det_pos)
  have a := congrArg (fun x : ENNReal =>
    (ENNReal.ofReal (Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt C.det))⁻¹*x) e
  simp only [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr z).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.div_eq_inv_mul,← ENNReal.ofReal_div_of_pos z] at a
  rw [a]
  congr 1
  have d := Real.sqrt_pos.mpr c.det_pos
  have h : 0 < Real.sqrt (2*Real.pi*g^2) := by positivity
  field_simp

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.law_mass
#print axioms XuGap.ActiveLaw.total
#print axioms XuGap.ActiveLaw.expectation
