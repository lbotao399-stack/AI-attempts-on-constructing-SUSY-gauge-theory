import WardLib.Pole
import WardLib.Spread
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Pointwise
open Complex Matrix Filter Topology MeasureTheory

/-! Unitary pairs act on `E4` by isometries, and these keep the measure of the unit sphere. Used by N8. -/
namespace GoT.WardProof.Turn

/-- Left multiplication by `euc u`, in coordinates. -/
def lm (u : E4) : E4 →ₗ[ℝ] E4 where
  toFun w := !₂[u 0 * w 0 - u 1 * w 1 - u 2 * w 2 - u 3 * w 3, u 0 * w 1 + u 1 * w 0 + u 2 * w 3 - u 3 * w 2,
    u 0 * w 2 - u 1 * w 3 + u 2 * w 0 + u 3 * w 1, u 0 * w 3 + u 1 * w 2 - u 2 * w 1 + u 3 * w 0]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

/-- Right multiplication by `(euc u)ᵀ`, in coordinates. -/
def rm (u : E4) : E4 →ₗ[ℝ] E4 where
  toFun w := !₂[w 0 * u 0 - w 1 * u 1 + w 2 * u 2 - w 3 * u 3, w 0 * u 1 + w 1 * u 0 + w 2 * u 3 + w 3 * u 2,
    -(w 0 * u 2) - w 1 * u 3 + w 2 * u 0 + w 3 * u 1, w 0 * u 3 - w 1 * u 2 - w 2 * u 1 + w 3 * u 0]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

theorem euc_lm (u w : E4) : euc (lm u w) = euc u * euc w := by
  simp only [Pole.euc_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [lm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [I_sq] <;> ring

theorem euc_rm (u w : E4) : euc (rm u w) = euc w * (euc u)ᵀ := by
  simp only [Pole.euc_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [I_sq] <;> ring

/-- A special unitary matrix is `euc u`. -/
theorem unitary_euc (A : SL2) (h : A.1 ∈ unitary M2) : ∃ u : E4, A.1 = euc u := by
  have e : A.1.adjugate = star A.1 := by
    have := Matrix.SpecialLinearGroup.coe_inv A
    rw [← this]
    have a : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    calc (A⁻¹).1 = (A⁻¹).1 * (A.1 * star A.1) := by rw [unitary.mul_star_self_of_mem h, mul_one]
      _ = star A.1 := by rw [← mul_assoc, a, one_mul]
  rw [adjugate_fin_two] at e
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  simp [Matrix.star_apply] at e00 e01
  refine ⟨!₂[(A.1 0 0).re, -(A.1 0 1).im, -(A.1 0 1).re, -(A.1 0 0).im], ?_⟩
  rw [Pole.euc_val]
  have e10 : A.1 1 0 = -conj (A.1 0 1) := by
    have : A.1 0 1 = -conj (A.1 1 0) := by rw [← e01, neg_neg]
    rw [this]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e10, Complex.ext_iff]

theorem det_euc (w : E4) : (euc w).det = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Pole.euc_val, det_fin_two_of]
  simp [Fin.sum_univ_four]
  linear_combination -((w 1 : ℂ) ^ 2 + (w 3 : ℂ) ^ 2) * I_sq

/-- The isometry of a unitary pair. -/
theorem isom (g : SL2 × SL2) (h1 : g.1.1 ∈ unitary M2) (h2 : g.2.1 ∈ unitary M2) :
    ∃ R : E4 ≃ₗᵢ[ℝ] E4, ∀ w, euc (R w) = g.1.1 * euc w * g.2.1ᵀ := by
  obtain ⟨u, hu⟩ := unitary_euc g.1 h1
  obtain ⟨v, hv⟩ := unitary_euc g.2 h2
  have k (w : E4) : euc (rm v (lm u w)) = g.1.1 * euc w * g.2.1ᵀ := by rw [euc_rm, euc_lm, hu, hv]
  let R : E4 →ₗᵢ[ℝ] E4 := ⟨rm v ∘ₗ lm u, fun w => by
    have e := congrArg Matrix.det (k w)
    rw [det_mul, det_mul, det_transpose, g.1.det_coe, g.2.det_coe, one_mul, mul_one, det_euc, det_euc, ofReal_inj] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e⟩
  exact ⟨R.toLinearIsometryEquiv rfl, k⟩

/-- An isometry on the unit sphere. -/
def sph (R : E4 ≃ₗᵢ[ℝ] E4) (w : Metric.sphere (0 : E4) 1) : Metric.sphere (0 : E4) 1 := ⟨R w, by simp⟩

theorem sph_measure (R : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving (sph R) (volume : Measure E4).toSphere (volume : Measure E4).toSphere := by
  have c : Continuous (sph R) := Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _
  refine ⟨c.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply c.measurable hs, Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ (c.measurable hs)]
  congr 1
  have e : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sph R ⁻¹' s) : Set E4) = R ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨t, ht, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨t, ht, R w, ⟨_, hw, rfl⟩, (R.map_smul t _).symm⟩
    · rintro ⟨t, ht, _, ⟨w, hw, rfl⟩, e⟩
      refine ⟨t, ht, R.symm w, ⟨⟨R.symm w, by simp⟩, ?_, rfl⟩, ?_⟩
      · change sph R _ ∈ s
        convert hw
        exact Subtype.ext (R.apply_symm_apply _)
      · rw [← R.symm.map_smul, e, R.symm_apply_apply]
  rw [e]
  exact R.measurePreserving.measure_preimage_equiv (f := R.toHomeomorph.toMeasurableEquiv) _

theorem average_sph (R : E4 ≃ₗᵢ[ℝ] E4) (f : Metric.sphere (0 : E4) 1 → ℂ) :
    ⨍ w, f (sph R w) ∂(volume : Measure E4).toSphere = ⨍ w, f w ∂(volume : Measure E4).toSphere := by
  have c : MeasurableEmbedding (sph R) := by
    refine (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ ?_ ?_).measurableEmbedding
    · exact Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _
    · intro a b e
      exact Subtype.ext (R.injective (congrArg Subtype.val e))
    · exact (Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _).isClosedMap
  rw [average_eq, average_eq, (sph_measure R).integral_comp c]

end GoT.WardProof.Turn
