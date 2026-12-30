import TargetReconstruction.ConeFromCharges

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper Cone
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {E : T.domain →ₗ[ℂ] T.domain}

private theorem lorentz_one : lorentz 1 = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [lorentz, metric, sigma, pauli, Matrix.trace_fin_two]

/-- Pure translations form a strongly continuous representation. -/
theorem rep (h : Wightman o T) : Rep (fun a => T.poincare a 1) where
  zero := h.poincare_one
  add a b := by
    simpa only [lorentz_one, Matrix.one_mulVec, WithLp.toLp_ofLp, one_mul]
      using h.poincare_mul a b 1 1
  cont ψ := (h.poincare_continuous ψ).comp (continuous_id.prodMk continuous_const)

/-- The orbit of a vector under translations. -/
def orbit (T : Theory V) (ψ : T.H) (a : Space) := T.poincare a 1 ψ

/-- The energy operator is the time momentum shifted by one. -/
def Energy (E : T.domain →ₗ[ℂ] T.domain) : Prop :=
  ∀ ψ, (E ψ : T.H) = ψ + T.momentum 3 ψ

/-- An orbit based on a domain vector is differentiable everywhere. -/
theorem diff (r : Regular T) (ψ : T.domain) : Differentiable ℝ (orbit T ψ) :=
  ((r.smooth ψ).mp ψ.property).differentiable (by simp)

/-- Differentiation of the orbit at zero depends linearly on the initial vector. -/
def gradient (r : Regular T) : T.domain →ₗ[ℂ] (Space →L[ℝ] T.H) where
  toFun ψ := fderiv ℝ (orbit T ψ) 0
  map_add' ψ φ := by
    have e : orbit T (↑(ψ + φ) : T.H) = orbit T ψ + orbit T φ := by
      funext a
      exact map_add (T.poincare a 1) _ _
    rw [e, fderiv_add (diff r ψ 0) (diff r φ 0)]
  map_smul' c ψ := by
    have e : orbit T (↑(c • ψ) : T.H) = c • orbit T ψ := by
      funext a
      exact map_smul (T.poincare a 1) _ _
    rw [e, fderiv_const_smul (diff r ψ 0), RingHom.id_apply]

/-- Evaluating the gradient in any direction gives the corresponding generator. -/
theorem grad_gen (r : Regular T) (ψ : T.domain) (b : Space) :
    Gen (fun a => T.poincare a 1) b ψ (gradient r ψ b) := by
  have hd := (diff r ψ 0).hasFDerivAt.hasLineDerivAt b
  simp only [HasLineDerivAt, zero_add] at hd
  exact hd

/-- The energy is given by evaluation of the gradient in the time direction. -/
theorem energy_eq (r : Regular T) (he : Energy E) (ψ : T.domain) :
    (E ψ : T.H) = ψ + -I • gradient r ψ (unit 3) := by
  rw [he ψ, Theory.momentum, HasDerivAt.deriv (grad_gen r ψ (unit 3))]

/-- A domain vector translated by a spacetime vector remains in the domain. -/
def move (h : Wightman o T) (a : Space) (ψ : T.domain) : T.domain :=
  ⟨orbit T ψ a, h.poincare_domain a 1 ψ ψ.property⟩

/-- The gradient after a translation is the translation of the original gradient. -/
theorem grad_move (h : Wightman o T) (r : Regular T) (ψ : T.domain) (a b : Space) :
    gradient r (move h a ψ) b = T.poincare a 1 (gradient r ψ b) := by
  apply HasDerivAt.unique (grad_gen r (move h a ψ) b)
  have hd := (((tr (fun c => T.poincare c 1) a).restrictScalars ℝ).hasFDerivAt
    (x := T.poincare ((0 : ℝ) • b) 1 ψ)).comp_hasDerivAt 0 (grad_gen r ψ b)
  refine hd.congr_of_eventuallyEq (.of_forall fun t => ?_)
  exact ((rep h).add_apply _ a ψ).symm.trans
    ((congrArg (orbit T ψ) (add_comm (t • b) a)).trans ((rep h).add_apply _ _ ψ))

/-- The orbit derivative at each point is the gradient of the translated vector. -/
theorem orbit_deriv (h : Wightman o T) (r : Regular T) (ψ : T.domain) (a : Space) :
    HasFDerivAt (orbit T ψ) (gradient r (move h a ψ)) a := by
  convert (diff r ψ a).hasFDerivAt using 1
  ext b
  rw [grad_move h r]
  apply HasDerivAt.unique _ ((diff r ψ a).hasFDerivAt.hasLineDerivAt b)
  exact (((tr (fun c => T.poincare c 1) a).restrictScalars ℝ).hasFDerivAt
    (x := T.poincare ((0 : ℝ) • b) 1 ψ) |>.comp_hasDerivAt 0 (grad_gen r ψ b)).congr_of_eventuallyEq
      (.of_forall fun t => (rep h).add_apply _ _ ψ)

/-- Energy commutes with translations on the domain. -/
theorem energy_move (h : Wightman o T) (r : Regular T) (he : Energy E) (ψ : T.domain) (a : Space) :
    E (move h a ψ) = move h a (E ψ) := by
  apply Subtype.ext
  change (E (move h a ψ) : T.H) = T.poincare a 1 (E ψ)
  rw [energy_eq r he, grad_move h r, energy_eq r he, map_add, map_smul]
  rfl

/-- Every energy power commutes with translations on the domain. -/
theorem pow_move (h : Wightman o T) (r : Regular T) (he : Energy E) (ψ : T.domain) (a : Space)
    (n : ℕ) : (E ^ n) (move h a ψ) = move h a ((E ^ n) ψ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, energy_move h r he, Module.End.mul_apply]

end
end TargetReconstruction.Charge
