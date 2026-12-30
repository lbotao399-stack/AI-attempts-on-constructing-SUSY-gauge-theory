import TargetReconstruction.ConeFromCharges.Smear

/-!
# Characters of the algebra of the translations

`alg U` is the bicommutant of the translations. It is a commutative C⋆-algebra and contains the smeared translations. A character that does not
vanish on one of them is given by a point of momentum space.
-/

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Cone
open MeasureTheory Filter Complex Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : Space → H ≃ₗᵢ[ℂ] H}

/-- The bicommutant of the translations. -/
def alg (U : Space → H ≃ₗᵢ[ℂ] H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (Set.range (tr U)) : Set (H →L[ℂ] H))

instance isClosed_alg : IsClosed (alg U : Set (H →L[ℂ] H)) := by
  rw [alg, StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

/-- What commutes with everything that commutes with the translations is in the algebra. -/
theorem mem_alg {x : H →L[ℂ] H} (hx : ∀ S, (∀ a, S * tr U a = tr U a * S) → S * x = x * S) : x ∈ alg U := by
  rw [alg, StarSubalgebra.mem_centralizer_iff]
  intro S hS
  have hS' : S ∈ StarSubalgebra.centralizer ℂ (Set.range (tr U)) := hS
  have hS'' := star_mem hS'
  rw [StarSubalgebra.mem_centralizer_iff] at hS' hS''
  exact ⟨hx S fun a => (hS' _ ⟨a, rfl⟩).1.symm, hx (star S) fun a => (hS'' _ ⟨a, rfl⟩).1.symm⟩

theorem tr_mem (a : Space) : tr U a ∈ alg U := mem_alg fun _ hS => hS a

theorem op_mem (h : Rep U) {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {g : X → ℂ} {u : X → Space} (hg : Integrable g μ) (hu : Continuous u) : op h hg hu ∈ alg U :=
  mem_alg fun S hS => op_comm h hg hu S hS

theorem alg_comm (h : Rep U) {x y : H →L[ℂ] H} (hx : x ∈ alg U) (hy : y ∈ alg U) : x * y = y * x := by
  rw [alg, StarSubalgebra.mem_centralizer_iff] at hx hy
  have ht : ∀ a, tr U a ∈ (StarSubalgebra.centralizer ℂ (Set.range (tr U)) : Set (H →L[ℂ] H)) := by
    intro a
    refine StarSubalgebra.mem_centralizer_iff ℂ |>.2 ?_
    rintro _ ⟨b, rfl⟩
    rw [star_tr h]
    exact ⟨tr_comm h _ _, tr_comm h _ _⟩
  refine (hy x (StarSubalgebra.mem_centralizer_iff ℂ |>.2 ?_)).1
  rintro _ ⟨a, rfl⟩
  exact hx _ (ht a)

/-- An element of the algebra that is not zero is seen by a character. -/
theorem exists_char (h : Rep U) (x : alg U) (hx : x ≠ 0) : ∃ χ : alg U →ₐ[ℂ] ℂ, χ x ≠ 0 := by
  letI : CommCStarAlgebra (alg U) :=
    { StarSubalgebra.cstarAlgebra (alg U) with mul_comm := fun a b => Subtype.ext (alg_comm h a.2 b.2) }
  by_contra! hn
  refine hx ((gelfandTransform_isometry (alg U)).injective ?_)
  ext φ
  rw [map_zero]
  exact hn (WeakDual.CharacterSpace.toAlgHom φ)

/-- Characters respect the adjoint. -/
theorem char_star (χ : alg U →ₐ[ℂ] ℂ) (x : alg U) : χ (star x) = conj (χ x) :=
  @map_star _ _ _ _ _ _ (AlgHomClass.instStarHomClass (A := alg U)) χ x

/-- Characters respect positivity of the real part. -/
theorem re_char_nonneg (χ : alg U →ₐ[ℂ] ℂ) (x : alg U) (hx : ∀ ψ, 0 ≤ (⟪ψ, (x : H →L[ℂ] H) ψ⟫_ℂ).re) : 0 ≤ (χ x).re := by
  have e : χ (x + star x) = ((2 * (χ x).re : ℝ) : ℂ) := by
    rw [map_add, char_star]
    exact Complex.add_conj _
  have p : (0 : H →L[ℂ] H) ≤ (x : H →L[ℂ] H) + star (x : H →L[ℂ] H) := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨IsSelfAdjoint.add_star_self _, fun ψ => ?_⟩
    change 0 ≤ (⟪(x : H →L[ℂ] H) ψ + star (x : H →L[ℂ] H) ψ, ψ⟫_ℂ).re
    rw [inner_add_left, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, Complex.add_re]
    have s : (⟪(x : H →L[ℂ] H) ψ, ψ⟫_ℂ).re = (⟪ψ, (x : H →L[ℂ] H) ψ⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [s]
    exact add_nonneg (hx ψ) (hx ψ)
  have m : χ (x + star x) ∈ spectrum ℂ (x + star x) := AlgHom.apply_mem_spectrum χ _
  rw [StarSubalgebra.spectrum_eq, e] at m
  have m' : 2 * (χ x).re ∈ spectrum ℝ ((x : H →L[ℂ] H) + star (x : H →L[ℂ] H)) :=
    (spectrum.algebraMap_mem_iff ℂ).1 m
  linarith [spectrum_nonneg_of_nonneg p m']

/-- The value of a character on a smeared translation. -/
theorem char_op (h : Rep U) (χ : alg U →ₐ[ℂ] ℂ) {f : Space → ℂ} (hf : Integrable f)
    {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {g : X → ℂ} {u : X → Space} (hg : Integrable g μ) (hu : Continuous u) :
    χ ⟨op h hg hu, op_mem h hg hu⟩ * χ ⟨op h hf continuous_id, op_mem h hf continuous_id⟩ =
      (∫ x, g x * χ ⟨tr U (u x), tr_mem _⟩ ∂μ) * χ ⟨op h hf continuous_id, op_mem h hf continuous_id⟩ := by
  let T : alg U := ⟨op h hf continuous_id, op_mem h hf continuous_id⟩
  let E : Space → alg U := fun a => ⟨tr U a, tr_mem a⟩ * T
  have hE : Continuous E := Continuous.subtype_mk (continuous_tr_mul_op h hf) _
  have hn : ∀ a, ‖E a‖ ≤ ‖T‖ := fun a => norm_tr_mul_le (U := U) a (T : H →L[ℂ] H)
  have hi : Integrable (fun x => g x • E (u x)) μ := by
    refine (hg.norm.mul_const ‖T‖).mono' (hg.aestronglyMeasurable.smul (hE.comp hu).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _)
  let ι : alg U →L[ℂ] (H →L[ℂ] H) :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_subtype_val }
  have key : (⟨op h hg hu, op_mem h hg hu⟩ : alg U) * T = ∫ x, g x • E (u x) ∂μ := by
    apply Subtype.ext
    ext ψ
    have c := ((ContinuousLinearMap.apply ℂ H ψ).comp ι).integral_comp_comm hi
    exact c
  change χ _ * χ T = _ * χ T
  rw [← map_mul, key]
  have c : ∫ x, χ (g x • E (u x)) ∂μ = χ (∫ x, g x • E (u x) ∂μ) := (AlgHom.toContinuousLinearMap χ).integral_comp_comm hi
  refine c.symm.trans ?_
  rw [← integral_mul_const]
  congr 1
  funext x
  rw [map_smul, map_mul, smul_eq_mul, mul_assoc]

/-- The character on the translations. -/
def value (χ : alg U →ₐ[ℂ] ℂ) (a : Space) : ℂ := χ ⟨tr U a, tr_mem a⟩

theorem value_add (h : Rep U) (χ : alg U →ₐ[ℂ] ℂ) (a b : Space) : value χ (a + b) = value χ a * value χ b := by
  rw [value, value, value, ← map_mul]
  exact congrArg χ (Subtype.ext (tr_add h a b))

theorem value_zero (h : Rep U) (χ : alg U →ₐ[ℂ] ℂ) : value χ 0 = 1 := by
  rw [value, ← map_one χ]
  exact congrArg χ (Subtype.ext (tr_zero h))

theorem norm_value (h : Rep U) (χ : alg U →ₐ[ℂ] ℂ) (a : Space) : ‖value χ a‖ = 1 := by
  have s : value χ (-a) = conj (value χ a) := by
    rw [value, value, ← char_star]
    exact congrArg χ (Subtype.ext (star_tr h a).symm)
  have m := value_add h χ a (-a)
  rw [add_neg_cancel, value_zero h, s, Complex.mul_conj, Complex.normSq_eq_norm_sq] at m
  have m' : ‖value χ a‖ ^ 2 = 1 := by exact_mod_cast m.symm
  nlinarith [norm_nonneg (value χ a)]

theorem continuous_value (h : Rep U) (χ : alg U →ₐ[ℂ] ℂ) {f : Space → ℂ} (hf : Integrable f)
    (h0 : χ ⟨op h hf continuous_id, op_mem h hf continuous_id⟩ ≠ 0) : Continuous (value χ) := by
  have c : Continuous fun a => χ (⟨tr U a, tr_mem a⟩ * ⟨op h hf continuous_id, op_mem h hf continuous_id⟩) :=
    (AlgHom.toContinuousLinearMap χ).continuous.comp (Continuous.subtype_mk (continuous_tr_mul_op h hf) _)
  have e : value χ = fun a => χ (⟨tr U a, tr_mem a⟩ * ⟨op h hf continuous_id, op_mem h hf continuous_id⟩) /
      χ ⟨op h hf continuous_id, op_mem h hf continuous_id⟩ := by
    funext a
    rw [map_mul, mul_div_cancel_right₀ _ h0]
    rfl
  rw [e]
  exact c.div_const _

end
end TargetReconstruction.Cone
