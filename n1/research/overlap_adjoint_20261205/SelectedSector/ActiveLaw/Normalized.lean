import ActiveLaw.Finite

/-! Normalized observables retain the full affine integral downstairs. The unnormalized Gaussian ratio has strictly positive finite expectation on the same active space. -/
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

variable (p : (fullSelectedGram W Y).PosDef) (c : C.PosDef) (hg : 0 < g)
    (b : Law W Y C w g)

include p c hg b in
theorem expectation_pos :
    0 < ∫ z, Real.exp (exponent W Y C w g z) ∂originalGaussianMeasure944 (active W.active C)⁻¹ := by
  rw [(exact_expectation W Y p c hg b).2]
  have a := p.inv.det_pos
  have d := c.det_pos
  positivity

include p c hg b in
theorem normalized {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (W.active → ℝ) → F} (hf : StronglyMeasurable f)
    (h : Integrable (fun x => Real.exp (-squares W Y x / g^2) • f x)) :
    let ν := originalGaussianMeasure944 (active W.active C)⁻¹
    (∫ x, Real.exp (-squares W Y x / g^2))⁻¹ •
      (∫ x, Real.exp (-squares W Y x / g^2) • f x) =
      (∫ z, Real.exp (exponent W Y C w g z) ∂ν)⁻¹ •
        (∫ z, Real.exp (exponent W Y C w g z) • f (translate W w g z) ∂ν) := by
  have e := observable W Y hf b c hg h
  have k := Real.sqrt_pos.mpr c.det_pos
  have a := Real.sqrt_pos.mpr p.inv.det_pos
  have d : 0 < Real.sqrt (2*Real.pi*g^2) := by positivity
  dsimp only
  rw [e.2,(exact_integral W Y p hg).2,(exact_expectation W Y p c hg b).2,smul_smul]
  congr 1
  field_simp

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.expectation_pos
#print axioms XuGap.ActiveLaw.normalized
