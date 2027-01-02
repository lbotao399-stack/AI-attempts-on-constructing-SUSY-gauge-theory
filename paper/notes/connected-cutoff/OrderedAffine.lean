import WickBoundary
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral

/-! # Time scaling of actual ordered tests

The determinant factor in the substitution depends only on the number
of slots and the time scaling. Thus the same factor works for every
choice of labels and smears with that number of slots. -/
namespace Paper.WickStrip
open Filter Set Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
local notation "Test" => 𝓢(Space,ℂ)
variable {k : ℕ} {ε t : ℝ}

def timeScaling (k : ℕ) (ht : 0 < t) : (Fin k → Space) ≃ₗ[ℝ] (Fin k → Space) where
  toFun x j := WithLp.toLp 2 fun μ => if μ = 3 then t * x j μ else x j μ
  invFun x j := WithLp.toLp 2 fun μ => if μ = 3 then t⁻¹ * x j μ else x j μ
  left_inv x := by
    funext j
    rw [WithLp.ext_iff]
    funext μ
    by_cases h : μ = 3 <;> simp [h,ht.ne']
  right_inv x := by
    funext j
    rw [WithLp.ext_iff]
    funext μ
    by_cases h : μ = 3 <;> simp [h,ht.ne']
  map_add' x y := by
    funext j
    rw [WithLp.ext_iff]
    funext μ
    by_cases h : μ = 3 <;> simp [h,mul_add]
  map_smul' c x := by
    funext j
    rw [WithLp.ext_iff]
    funext μ
    by_cases h : μ = 3 <;> simp [h,mul_left_comm t c]

theorem ordered_affine (ht : 0 < t) (ε : ℝ) (x : Fin k → Space) :
    ordered ε t x = ordered ε t (0 : Fin k → Space) + timeScaling k ht x := by
  funext j
  rw [WithLp.ext_iff]
  funext μ
  by_cases h : μ = 3 <;> simp [ordered,timeScaling,h]

theorem linear_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (e : E ≃ₗ[ℝ] E) (b : E) (G : E → ℂ) :
    (∫ x, G (b + e x) ∂μ) = |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| • (∫ x, G x ∂μ) := by
  have hd : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  let em := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  calc
    _ = ∫ y, G (b+y) ∂(Measure.map (e : E →ₗ[ℝ] E) μ) :=
      (integral_map_equiv (μ:=μ) em (fun y => G (b+y))).symm
    _ = _ := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hd,integral_smul_measure,
        ENNReal.toReal_ofReal (abs_nonneg _),integral_add_left_eq_self]

open scoped ContDiff

theorem ordered_test (hε : 0 < ε) (ht : 0 < t) (hu : t < ε/2)
    (h : Fin k → Test) (hs : ∀ j x, x ∈ tsupport (h j) → ‖x‖ ≤ 1) :
    ∃ F : 𝓢(Fin k → Space,ℂ), TimeOrdered F ∧
      ∀ x : Fin k → Space, F (ordered ε t x) = ∏ j, h j (x j) := by
  let e := (timeScaling k ht).toContinuousLinearEquiv
  let b := ordered ε t (0 : Fin k → Space)
  let F (y : Fin k → Space) := ∏ j, h j (e.symm (y-b) j)
  have he (x : Fin k → Space) : ordered ε t x = b + e x := ordered_affine ht ε x
  have hf (x : Fin k → Space) : F (ordered ε t x) = ∏ j, h j (x j) := by
    simp only [F,he,add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]
  have hc : Continuous (ordered (k:=k) ε t) := by
    rw [show ordered (k:=k) ε t = fun x => b + e x from funext he]
    exact continuous_const.add e.continuous
  let K := Metric.closedBall (0:Fin k → Space) 1
  have hk : IsCompact (ordered ε t '' K) := (isCompact_closedBall _ _).image hc
  have hfK : tsupport F ⊆ ordered ε t '' K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    let x := e.symm (y-b)
    have heq : ordered ε t x = y := by
      rw [he,show e x = y - b from e.apply_symm_apply _]
      abel
    refine ⟨x,?_,heq⟩
    change F y ≠ 0 at hy
    rw [← heq,hf] at hy
    unfold K
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    apply hs j (x j)
    apply subset_tsupport
    intro hj
    exact hy (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hF : HasCompactSupport F := hk.of_isClosed_subset (isClosed_tsupport _) hfK
  have hd : ContDiff ℝ ∞ F := by
    unfold F
    refine contDiff_prod fun j _ => ((h j).smooth ⊤).comp ?_
    have he' : ContDiff ℝ ∞ (fun y => e.symm (y-b)) :=
      e.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (contDiff_pi.mp he') j
  refine ⟨hF.toSchwartzMap hd,⟨hF,?_⟩,hf⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hfK hy
  exact ordered_lt hε (t:=t) (by rwa [abs_of_pos ht])
    (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hx : ‖x‖ ≤ 1)

theorem time_product_ne_zero (l : Fin k → Field) : (∏ j, timeFactor (l j)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  cases l j with
  | bilinear u => exact one_ne_zero
  | strength ρ σ β =>
    simp only [timeFactor]
    apply mul_ne_zero
    · split <;> simp
    · split <;> simp

theorem ordered_schwinger (T : QuantumTheory) (ht : 0 < t) (l : Fin k → Field)
    (h : Fin k → Test) (F : 𝓢(Fin k → Space,ℂ))
    (hf : ∀ x : Fin k → Space, F (ordered ε t x) = ∏ j, h j (x j)) :
    orderedIntegral T l h ε t =
      ((|(LinearMap.det (timeScaling k ht : (Fin k → Space) →ₗ[ℝ] (Fin k → Space)))⁻¹| : ℝ) : ℂ) *
        ((∏ j, timeFactor (l j))⁻¹ * T.schwinger l F) := by
  let a := ∏ j, timeFactor (l j)
  have ha : a ≠ 0 := time_product_ne_zero l
  let G (y : Fin k → Space) := F y * a * T.continued l (euclidean y)
  have he (x : Fin k → Space) : a⁻¹ * G (ordered ε t x) =
      (∏ j, h j (x j)) * T.continued l (euclidean (ordered ε t x)) := by
    unfold G
    rw [hf]
    field_simp
  unfold orderedIntegral
  simp_rw [← he]
  rw [integral_const_mul]
  have hc := linear_substitution volume (timeScaling k ht)
    (ordered ε t (0 : Fin k → Space)) G
  simp_rw [← ordered_affine ht ε] at hc
  rw [hc,Complex.real_smul,mul_left_comm] <;> rfl

/-- Every hypothesis on the positive real axis is now a reading of an
actual compact ordered test, with the field time factors removed. -/
theorem schwinger_identity {ι : Type*} [Fintype ι]
    {T : QuantumTheory} (hw : IsWightman T)
    (l : ι → Fin k → Field) (h : ι → Fin k → Test)
    (hs : ∀ p j x, x ∈ tsupport (h p j) → ‖x‖ ≤ 1)
    (c : ι → ℂ → ℂ) (dc : ∀ p, Differentiable ℂ (c p))
    (he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ∀ F : ι → 𝓢(Fin k → Space,ℂ), (∀ p, TimeOrdered (F p)) →
        (∀ p (x : Fin k → Space), F p (ordered ε t x) = ∏ j, h p j (x j)) →
        ∑ p, c p (t:ℂ) * ((∏ j, timeFactor (l p j))⁻¹ * T.schwinger (l p) (F p)) = 0) :
    ∑ p, c p I * ⟪T.vacuum,T.word (List.ofFn fun j => (l p j,h p j))
      ⟨T.vacuum,hw.vacuum_mem⟩⟫_ℂ = 0 := by
  refine boundary_identity hw l h hs c dc ?_
  filter_upwards [he,self_mem_nhdsWithin] with ε hE hε
  have hε' : 0 < ε := hε
  filter_upwards [hE,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hε'))] with t ht ht' hu
  have hpos : 0 < t := ht'
  choose F hF hval using fun p => ordered_test hε' hpos hu (h p) (hs p)
  have hz := ht F hF hval
  let a : ℂ := |(LinearMap.det (timeScaling k hpos :
    (Fin k → Space) →ₗ[ℝ] (Fin k → Space)))⁻¹|
  calc
    _ = a * ∑ p, c p (t:ℂ) * ((∏ j, timeFactor (l p j))⁻¹ * T.schwinger (l p) (F p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [ordered_schwinger T hpos (l p) (h p) (F p) (hval p)]
      exact mul_left_comm _ a _
    _ = 0 := by rw [hz,mul_zero]

end
end Paper.WickStrip
