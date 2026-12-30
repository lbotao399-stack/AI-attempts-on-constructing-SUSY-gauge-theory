import TargetReconstruction.ChargeDomain.Bounds
import TargetReconstruction.ChargeDomain.Orbit
import TargetReconstruction.ChargeDomain.Factor

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper Cone
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {E : T.domain →ₗ[ℂ] T.domain}

/-- The coordinates of a smooth vector are its successive energy powers. -/
def coord (E : T.domain →ₗ[ℂ] T.domain) (n : ℕ) : T.domain →ₗ[ℂ] T.H :=
  T.domain.subtype.comp (E ^ n)

/-- The zeroth coordinate is the inclusion of the domain. -/
theorem coord_zero (E : T.domain →ₗ[ℂ] T.domain) (ψ : T.domain) : coord E 0 ψ = ψ := by
  simp [coord]

/-- The next coordinate applies energy once more. -/
theorem coord_succ (E : T.domain →ₗ[ℂ] T.domain) (n : ℕ) (ψ : T.domain) :
    coord E (n + 1) ψ = E ((E ^ n) ψ) := by
  rw [coord, pow_succ']
  rfl

/-- The energy norms increase with the exponent. -/
theorem increasing (h : Wightman o T) (r : Regular T) (he : Energy E) (ψ : T.domain) :
    Monotone fun n => ‖coord E n ψ‖ := by
  apply monotone_nat_of_le_succ
  intro n
  rw [coord_succ, energy_eq r he]
  exact (axis_bounds (rep h) h.spectrum (fun i => grad_gen r ((E ^ n) ψ) (unit i)) 3).1

/-- A bound on the axes bounds the full derivative in operator norm. -/
theorem norm_four (L : Space →L[ℝ] T.H) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ i, ‖L (unit i)‖ ≤ c) : ‖L‖ ≤ 4 * c := by
  apply L.opNorm_le_bound (by positivity)
  intro b
  have hs (i : Fin 4) : ‖b i • L (unit i)‖ ≤ ‖b‖ * c := by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le b i) (hl i) (norm_nonneg _) (norm_nonneg _)
  conv_lhs => rw [Cone.expand b]
  simp only [map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  apply le_trans (add_le_add (norm_add_le _ _) (hs 3))
  apply le_trans (add_le_add (add_le_add (norm_add_le _ _) (hs 2)) le_rfl)
  linarith [hs 0, hs 1]

/-- A single bounded map applied to shifted energy recovers the entire orbit derivative. -/
theorem derivative_factor (h : Wightman o T) (r : Regular T) (he : Energy E) :
    ∃ L : T.H →L[ℂ] (Space →L[ℝ] T.H), ∀ (ψ : T.domain) (a : Space),
      HasFDerivAt (orbit T ψ) (L (orbit T (E ψ) a)) a := by
  have hb (ψ : T.domain) : ‖gradient r ψ‖ ≤ 4 * ‖(E ψ : T.H)‖ := by
    refine norm_four _ (norm_nonneg _) fun i => ?_
    rw [energy_eq r he]
    exact (axis_bounds (rep h) h.spectrum (fun j => grad_gen r ψ (unit j)) i).2
  obtain ⟨L, hL⟩ := factor (gradient r) (T.domain.subtype.comp E) ⟨4, hb⟩
  refine ⟨L, fun ψ a => ?_⟩
  have eq : L (E (move h a ψ)) = gradient r (move h a ψ) := hL _
  rw [energy_move h r he] at eq
  change HasFDerivAt _ (L (move h a (E ψ))) _
  rw [eq]
  exact orbit_deriv h r ψ a

/-- Cyclicity gives density of the zeroth coordinate. -/
theorem dense (h : Wightman o T) (E : T.domain →ₗ[ℂ] T.domain) :
    DenseRange (coord E 0) := by
  have hd : Dense (T.domain : Set T.H) := by
    apply h.cyclic.mono
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact Subtype.property _
  apply hd.mono
  exact fun ψ hψ => ⟨⟨ψ, hψ⟩, coord_zero _ _⟩

end
end TargetReconstruction.Charge
