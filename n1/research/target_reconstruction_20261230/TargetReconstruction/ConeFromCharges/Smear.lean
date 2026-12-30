import TargetReconstruction.Statements

/-!
# Smeared translations

`op` is the bounded operator `∫ g(x) U(u x) dμ(x)` for an integrable function `g` and a continuous family `u` of translations.
-/

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Cone
open MeasureTheory Filter Complex Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : Space → H ≃ₗᵢ[ℂ] H}

/-- A strongly continuous unitary representation of the translations. -/
structure Rep (U : Space → H ≃ₗᵢ[ℂ] H) : Prop where
  zero : U 0 = .refl ℂ H
  add : ∀ a b, U (a + b) = (U b).trans (U a)
  cont : ∀ ψ, Continuous fun a => U a ψ

theorem Rep.zero_apply (h : Rep U) (ψ : H) : U 0 ψ = ψ := by rw [h.zero]; rfl

theorem Rep.add_apply (h : Rep U) (a b : Space) (ψ : H) : U (a + b) ψ = U a (U b ψ) := by rw [h.add]; rfl

/-- The translation as a bounded operator. -/
def tr (U : Space → H ≃ₗᵢ[ℂ] H) (a : Space) : H →L[ℂ] H := (U a).toLinearIsometry.toContinuousLinearMap

theorem tr_apply (a : Space) (ψ : H) : tr U a ψ = U a ψ := rfl

theorem tr_add (h : Rep U) (a b : Space) : tr U (a + b) = tr U a * tr U b := by
  ext ψ
  exact h.add_apply a b ψ

theorem tr_zero (h : Rep U) : tr U 0 = 1 := by
  ext ψ
  exact h.zero_apply ψ

theorem tr_comm (h : Rep U) (a b : Space) : tr U a * tr U b = tr U b * tr U a := by
  rw [← tr_add h, ← tr_add h, add_comm]

theorem star_tr (h : Rep U) (a : Space) : star (tr U a) = tr U (-a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪U (-a) x, y⟫_ℂ = ⟪x, U a y⟫_ℂ
  rw [← (U a).inner_map_map (U (-a) x) y, ← h.add_apply, add_neg_cancel, h.zero_apply]

theorem norm_tr_mul_le (a : Space) (T : H →L[ℂ] H) : ‖tr U a * T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
  change ‖U a (T ψ)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact T.le_opNorm ψ

section Op
variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {g g' : X → ℂ} {u : X → Space}

theorem integrable_orbit (h : Rep U) (hg : Integrable g μ) (hu : Continuous u) (ψ : H) :
    Integrable (fun x => g x • U (u x) ψ) μ := by
  have m : AEStronglyMeasurable (fun x => U (u x) ψ) μ := ((h.cont ψ).comp hu).aestronglyMeasurable
  refine (hg.norm.mul_const ‖ψ‖).mono' (hg.aestronglyMeasurable.smul m) (.of_forall fun x => ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map]

/-- The operator `∫ g(x) U(u x) dμ(x)`. -/
def op (h : Rep U) (hg : Integrable g μ) (hu : Continuous u) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ x, g x • U (u x) ψ ∂μ
      map_add' := fun ψ χ => by
        rw [← integral_add (integrable_orbit h hg hu ψ) (integrable_orbit h hg hu χ)]
        congr 1
        funext x
        rw [map_add, smul_add]
      map_smul' := fun c ψ => by
        rw [RingHom.id_apply, ← integral_smul]
        congr 1
        funext x
        rw [map_smul, smul_comm] }
    (∫ x, ‖g x‖ ∂μ) fun ψ => by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      rw [← integral_mul_const]
      congr 1
      funext x
      rw [norm_smul, LinearIsometryEquiv.norm_map]

theorem op_apply (h : Rep U) (hg : Integrable g μ) (hu : Continuous u) (ψ : H) :
    op h hg hu ψ = ∫ x, g x • U (u x) ψ ∂μ := rfl

theorem norm_op_le (h : Rep U) (hg : Integrable g μ) (hu : Continuous u) : ‖op h hg hu‖ ≤ ∫ x, ‖g x‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

theorem op_sub (h : Rep U) (hg : Integrable g μ) (hg' : Integrable g' μ) (hu : Continuous u) :
    op h hg hu - op h hg' hu = op h (hg.sub hg') hu := by
  ext ψ
  change (∫ x, g x • U (u x) ψ ∂μ) - ∫ x, g' x • U (u x) ψ ∂μ = ∫ x, (g - g') x • U (u x) ψ ∂μ
  rw [← integral_sub (integrable_orbit h hg hu ψ) (integrable_orbit h hg' hu ψ)]
  congr 1
  funext x
  rw [Pi.sub_apply, sub_smul]

/-- An operator that commutes with all translations commutes with the smeared ones. -/
theorem op_comm (h : Rep U) (hg : Integrable g μ) (hu : Continuous u) (S : H →L[ℂ] H)
    (hS : ∀ a, S * tr U a = tr U a * S) : S * op h hg hu = op h hg hu * S := by
  ext ψ
  change S (∫ x, g x • U (u x) ψ ∂μ) = ∫ x, g x • U (u x) (S ψ) ∂μ
  rw [← S.integral_comp_comm (integrable_orbit h hg hu ψ)]
  congr 1
  funext x
  rw [map_smul]
  congr 1
  exact DFunLike.congr_fun (hS (u x)) ψ

end Op

/-! ## Norm continuity -/

/-- Translations are continuous in `L¹`. -/
theorem tendsto_translate {f : Space → ℂ} (hf : Integrable f) (a₀ : Space) :
    Tendsto (fun a => ∫ x : Space, ‖f (x - a) - f (x - a₀)‖) (𝓝 a₀) (𝓝 0) := by
  let G : C(Space, C(Space, Space)) := (ContinuousMap.mk (fun p : Space × Space => p.2 - p.1) (by fun_prop)).curry
  have hG : ∀ a, MeasurePreserving (G a) (volume : Measure Space) volume := fun a => measurePreserving_sub_right volume a
  have hi : ∀ a, Integrable (fun x => f (x - a)) := fun a => (hG a).integrable_comp_of_integrable hf
  have hc : Continuous fun a => Lp.compMeasurePreserving (G a) (hG a) (hf.toL1 f) :=
    continuous_const.compMeasurePreservingLp G.continuous hG ENNReal.one_ne_top
  refine (tendsto_iff_norm_sub_tendsto_zero.1 (hc.tendsto a₀)).congr fun a => ?_
  have e : Lp.compMeasurePreserving (G a) (hG a) (hf.toL1 f) - Lp.compMeasurePreserving (G a₀) (hG a₀) (hf.toL1 f) =
      ((hi a).sub (hi a₀)).toL1 ((fun x => f (x - a)) - fun x => f (x - a₀)) := rfl
  rw [e, L1.norm_of_fun_eq_integral_norm]
  rfl

theorem tr_mul_op (h : Rep U) {f : Space → ℂ} (hf : Integrable f) (hf' : ∀ a, Integrable fun x => f (x - a)) (a : Space) :
    tr U a * op h hf continuous_id = op h (hf' a) continuous_id := by
  ext ψ
  change tr U a (∫ x, f x • U (id x) ψ) = ∫ x, f (x - a) • U x ψ
  rw [← (tr U a).integral_comp_comm (integrable_orbit h hf continuous_id ψ),
    ← integral_sub_right_eq_self (fun x => tr U a (f x • U (id x) ψ)) a]
  congr 1
  funext x
  rw [map_smul, tr_apply, id, ← h.add_apply, add_sub_cancel]

/-- For an integrable `f` the operators `U(a) ∫ f U` depend continuously on `a` in the norm. -/
theorem continuous_tr_mul_op (h : Rep U) {f : Space → ℂ} (hf : Integrable f) :
    Continuous fun a => tr U a * op h hf continuous_id := by
  have hf' : ∀ a, Integrable fun x => f (x - a) := fun a =>
    (measurePreserving_sub_right (volume : Measure Space) a).integrable_comp_of_integrable hf
  rw [continuous_iff_continuousAt]
  intro a₀
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) (tendsto_translate hf a₀))
  change ‖tr U a * op h hf continuous_id - tr U a₀ * op h hf continuous_id‖ ≤ _
  rw [tr_mul_op h hf hf', tr_mul_op h hf hf', op_sub]
  exact norm_op_le h _ _

end
end TargetReconstruction.Cone
