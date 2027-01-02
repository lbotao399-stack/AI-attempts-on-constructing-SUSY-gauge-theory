import ActiveLaw.Observable

/-! Pass to real expectations only after proving finiteness. The constants use the actual nonzero active-dimensional Jacobian and the same selected affine residual. -/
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

theorem read {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ} {a : ℝ}
    (p : ∀ x, 0 ≤ f x) (m : Measurable fun x => ENNReal.ofReal (f x))
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) = ENNReal.ofReal a) (ha : 0 ≤ a) :
    Integrable f ν ∧ (∫ x, f x ∂ν) = a := by
  have e : Measurable f := by
    simpa only [ENNReal.toReal_ofReal (p _)] using m.ennreal_toReal
  have u : 0 ≤ᵐ[ν] f := Eventually.of_forall p
  refine ⟨⟨e.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal u).mpr ?_⟩,?_⟩
  · rw [h]; exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae u e.aestronglyMeasurable,h,ENNReal.toReal_ofReal ha]

variable (p : (fullSelectedGram W Y).PosDef) (c : C.PosDef) (hg : 0 < g)

include p hg in
theorem exact_integral :
    Integrable (fun x => Real.exp (-squares W Y x / g^2)) ∧
    (∫ x, Real.exp (-squares W Y x / g^2)) =
      Real.sqrt (2*Real.pi*g^2)^W.active.card * Real.sqrt (fullSelectedGram W Y)⁻¹.det *
        Real.exp (-energy W Y (minimizer W Y)/g^2) :=
  read (fun _ => (Real.exp_pos _).le) (weight_measurable W Y g) (total W Y p hg) (by positivity)

include p c hg in
theorem exact_expectation (b : Law W Y C w g) :
    let ν := originalGaussianMeasure944 (active W.active C)⁻¹
    Integrable (fun z => Real.exp (exponent W Y C w g z)) ν ∧
    (∫ z, Real.exp (exponent W Y C w g z) ∂ν) =
      Real.sqrt (fullSelectedGram W Y)⁻¹.det / Real.sqrt C.det *
        Real.exp (-energy W Y (minimizer W Y)/g^2) :=
  read (fun _ => (Real.exp_pos _).le) b.2.2.1 (expectation W Y p c hg b) (by positivity)

theorem lower (p : (fullSelectedGram W Y).PosDef) (hg : 0 < g) :
    0 < ∫ x, Real.exp (-squares W Y x / g^2) := by
  rw [(exact_integral W Y p hg).2]
  have e := p.inv.det_pos
  positivity

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.read
#print axioms XuGap.ActiveLaw.exact_integral
#print axioms XuGap.ActiveLaw.exact_expectation
#print axioms XuGap.ActiveLaw.lower
