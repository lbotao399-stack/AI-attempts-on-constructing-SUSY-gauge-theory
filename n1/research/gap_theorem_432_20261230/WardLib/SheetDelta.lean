import WardLib.ArcSpan
import WardLib.SheetSpace
import XuGap.SphereGradient

noncomputable section

open scoped ComplexConjugate InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

/-! The angular expansion of T10: evaluation of polynomials on the sphere of directions, minus the mean. -/

namespace GoT.WardLib.SheetSpace

open Tens GoT.WardProof GoT.WardProof.SphereMean

/-- Two directions lie on a great circle. -/
theorem circle {u w : E4} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ (η : E4) (θ : ℝ), ‖η‖ = 1 ∧ ⟪u, η⟫_ℝ = 0 ∧ arc u η θ = w := by
  set c := ⟪u, w⟫_ℝ with hc
  set v := w - c • u with hv
  have uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have ww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have uv : ⟪u, v⟫_ℝ = 0 := by rw [hv, inner_sub_right, inner_smul_right, uu, ← hc]; ring
  have vv : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, uu, ww, real_inner_comm, ← hc]
    simp; ring
  have cb : |c| ≤ 1 := by
    have := abs_real_inner_le_norm u w
    rwa [hu, hw, one_mul] at this
  have co : Real.cos (Real.arccos c) = c := Real.cos_arccos (abs_le.mp cb).1 (abs_le.mp cb).2
  have si : Real.sin (Real.arccos c) = ‖v‖ := by
    rw [Real.sin_arccos, ← vv, Real.sqrt_sq (norm_nonneg _)]
  by_cases v0 : v = 0
  · refine ⟨!₂[-u 1, u 0, -u 3, u 2], Real.arccos c, ?_, ?_, ?_⟩
    · rw [← hu, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp [Fin.sum_univ_four]; ring
    · simp [PiLp.inner_apply, Fin.sum_univ_four]; ring
    · rw [arc, co, si, v0, norm_zero, zero_smul, add_zero]
      exact (sub_eq_zero.mp v0).symm
  · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
    refine ⟨‖v‖⁻¹ • v, Real.arccos c, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    · rw [inner_smul_right, uv, mul_zero]
    · rw [arc, co, si, smul_smul, mul_inv_cancel₀ n0, one_smul, hv]; abel

def darc (u η : E4) (t : ℝ) : E4 := -Real.sin t • u + Real.cos t • η

theorem arc_facts {u η : E4} (hu : ‖u‖ = 1) (hη : ‖η‖ = 1) (o : ⟪u, η⟫_ℝ = 0) (t : ℝ) :
    ‖arc u η t‖ = 1 ∧ ‖darc u η t‖ = 1 ∧ ⟪arc u η t, darc u η t⟫_ℝ = 0 := by
  have uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have ww : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη, one_pow]
  have o' : ⟪η, u⟫_ℝ = 0 := by rw [real_inner_comm, o]
  have k := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
    simp only [arc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, uu, ww, o, o', conj_trivial]
    linear_combination k
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
    simp only [darc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, uu, ww, o, o', conj_trivial]
    linear_combination k
  · simp only [arc, darc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, uu, ww, o, o', conj_trivial]
    ring

/-- evaluation along a great circle -/
theorem arc_e1 (D : ℕ) (u η : E4) (t : ℝ) :
    HasDerivAt (fun t => e1 D (arc u η t)) (dL D (e2 D (arc u η t) (darc u η t))) t := by
  refine dL_ten D (fun t => cx (arc u η t)) (cx (darc u η t)) t fun a => ?_
  have := (((Real.hasDerivAt_cos t).mul_const (u a)).add ((Real.hasDerivAt_sin t).mul_const (η a))).ofReal_comp
  simpa [cx, arc, darc] using this

theorem arc_e1' (D : ℕ) (u η : E4) : HasDerivAt (fun t => e1 D (arc u η t)) (dL D (e2 D u η)) 0 := by
  simpa [arc, darc] using arc_e1 D u η 0

/-! ### coordinates -/

abbrev d₁ (D : ℕ) : ℕ := Fintype.card (Fin D → Idx)

abbrev d₂ (D : ℕ) : ℕ := Module.finrank ℂ (B D)

def iA (D : ℕ) : E D ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d₁ D)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivFin (Fin D → Idx))

def jB (D : ℕ) : EuclideanSpace ℂ (Fin (d₂ D)) ≃ₗᵢ[ℂ] B D := (stdOrthonormalBasis ℂ (B D)).repr.symm

/-- the coordinates of a one-form test -/
def jj (D : ℕ) : EuclideanSpace ℂ (Fin (d₂ D)) →ₗ[ℂ] E D := (B D).subtype ∘ₗ (jB D).toLinearEquiv.toLinearMap

theorem jj_apply {D : ℕ} (b) : jj D b = (jB D b : E D) := rfl

theorem jj_mem {D : ℕ} (b) : jj D b ∈ B D := (jB D b).2

theorem jj_surj {D : ℕ} {x : E D} (hx : x ∈ B D) : jj D ((jB D).symm ⟨x, hx⟩) = x := by
  change ((jB D ((jB D).symm ⟨x, hx⟩) : B D) : E D) = x
  rw [LinearIsometryEquiv.apply_symm_apply]

def toF (w : S3) : XuGap.UnitSphere₃ := ⟨w.1, norm_S3 w⟩

theorem toF_m : Measurable toF := measurable_subtype_coe.subtype_mk

theorem toF_val (w : S3) : (toF w).1 = w.1 := by unfold toF; rfl

section gen

set_option linter.unusedSectionVars false

variable {D : ℕ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A] (i : E D →L[ℂ] A)

theorem gen_int : Integrable (fun w : S3 => i (e1 D w - m D)) ν :=
  i.integrable_comp ((int_e1 D).sub (integrable_const _))

theorem gen_zero : ∫ w : S3, i (e1 D w - m D) ∂ν = 0 := by
  have a : ∫ w : S3, i (e1 D w - m D) ∂ν = i (∫ w : S3, (e1 D w - m D) ∂ν) :=
    i.integral_comp_comm ((int_e1 D).sub (integrable_const (m D)))
  rw [a, integral_sub (int_e1 D) (integrable_const _)]
  simp [m]

theorem push_int {f : E4 → A} (c : Continuous f) (h : Integrable (fun w : S3 => f w) ν) :
    Integrable (fun w : XuGap.UnitSphere₃ => f w.1) (ν.map toF) := by
  have sm : AEStronglyMeasurable (fun w : XuGap.UnitSphere₃ => f w.1) (ν.map toF) :=
    (c.stronglyMeasurable.comp_measurable measurable_subtype_coe).aestronglyMeasurable
  rw [integrable_map_measure sm toF_m.aemeasurable]
  simpa only [Function.comp_def, toF_val] using h

theorem push_zero {f : E4 → A} (c : Continuous f) :
    ∫ w : XuGap.UnitSphere₃, f w.1 ∂(ν.map toF) = ∫ w : S3, f w ∂ν := by
  have sm : AEStronglyMeasurable (fun w : XuGap.UnitSphere₃ => f w.1) (ν.map toF) :=
    (c.stronglyMeasurable.comp_measurable measurable_subtype_coe).aestronglyMeasurable
  rw [integral_map toF_m.aemeasurable sm]
  simp only [toF_val]

theorem gen_cont : Continuous fun w : E4 => i (e1 D w - m D) := i.continuous.comp ((cont_e1 D).sub continuous_const)

omit [CompleteSpace A] in
theorem gen_arc {u w : E4} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : ∃ (c : ℝ → A) (v : ℝ → B D),
    c 0 = i (e1 D u - m D) ∧ c 1 = i (e1 D w - m D) ∧ ∀ t, HasDerivAt c (i (dL D (v t))) t := by
  obtain ⟨η, θ, hη, o, e⟩ := circle hu hw
  have mem (t : ℝ) : (θ : ℂ) • e2 D (arc u η (t * θ)) (darc u η (t * θ)) ∈ B D :=
    let f := arc_facts hu hη o (t * θ)
    Submodule.smul_mem _ _ (e2_mem f.1 f.2.1 f.2.2)
  refine ⟨fun t => i (e1 D (arc u η (t * θ)) - m D), fun t => ⟨_, mem t⟩, ?_, ?_, fun t => ?_⟩
  · simp [arc]
  · simp only [one_mul, e]
  · have k := ((arc_e1 D u η (t * θ)).scomp t ((hasDerivAt_id t).mul_const θ)).sub_const (m D)
    have l := (i.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t k
    refine l.congr_deriv ?_
    change i _ = i _
    congr 1
    rw [map_smul, one_mul]
    exact (Complex.coe_smul _ _).symm

end gen

/-- the coordinates as a continuous map -/
irreducible_def iC (D : ℕ) : E D →L[ℂ] EuclideanSpace ℂ (Fin (d₁ D)) := (iA D).toContinuousLinearEquiv.toContinuousLinearMap

theorem iC_eq (D : ℕ) (x : E D) : iC D x = iA D x := by rw [iC]; rfl

theorem Δ_int (D : ℕ) : Integrable (fun w : XuGap.UnitSphere₃ => iC D (e1 D w.1 - m D)) (ν.map toF) :=
  push_int (gen_cont (iC D)) (gen_int (iC D))

theorem Δ_zero (D : ℕ) : ∫ w : XuGap.UnitSphere₃, iC D (e1 D w.1 - m D) ∂(ν.map toF) = 0 :=
  (push_zero (gen_cont (iC D))).trans (gen_zero (iC D))

theorem Δ_arc (D : ℕ) (u w : XuGap.UnitSphere₃) :
    ∃ (c : ℝ → EuclideanSpace ℂ (Fin (d₁ D))) (v : ℝ → EuclideanSpace ℂ (Fin (d₂ D))),
    c 0 = iC D (e1 D u.1 - m D) ∧ c 1 = iC D (e1 D w.1 - m D) ∧
      ∀ t, HasDerivAt c (((iC D).toLinearMap ∘ₗ dL D ∘ₗ jj D) (v t)) t := by
  obtain ⟨c, v, a, b, h⟩ := gen_arc (iC D) u.2 w.2
  refine ⟨c, fun t => (jB D).symm (v t), a, b, fun t => ?_⟩
  have e : jj D ((jB D).symm (v t)) = v t := jj_surj (v t).2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  exact h t

def Δ (D : ℕ) : XuGap.AngularExpansion XuGap.UnitSphere₃ (EuclideanSpace ℂ (Fin (d₁ D))) (EuclideanSpace ℂ (Fin (d₂ D))) where
  μ := ν.map toF
  prob := Measure.isProbabilityMeasure_map toF_m.aemeasurable
  ev w := iC D (e1 D w.1 - m D)
  int := Δ_int D
  zero := Δ_zero D
  d := (iC D).toLinearMap ∘ₗ dL D ∘ₗ jj D
  arc := Δ_arc D

theorem Δ_ev (D w) : (Δ D).ev w = iA D (e1 D w.1 - m D) := iC_eq D _

theorem Δ_d (D b) : (Δ D).d b = iA D (dL D (jj D b)) := iC_eq D _

/-! ### the stabilizer -/

instance ipE (D : ℕ) : InnerProductSpace ℂ (E D) := PiLp.innerProductSpace _

theorem jj_inner {D : ℕ} (x y : EuclideanSpace ℂ (Fin (d₂ D))) : ⟪jj D x, jj D y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [jj_apply, jj_apply, ← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map]

/-- A matrix `H` that keeps `B` and its adjoint, on coordinates. -/
theorem stab {D : ℕ} (H : Matrix (Fin 4) (Fin 4) ℂ) (hs : Hᴴ = H) (hB : ∀ x ∈ B D, act D H x ∈ B D) :
    ∃ (T : Module.End ℂ (EuclideanSpace ℂ (Fin (d₂ D)))) (R : Module.End ℂ (EuclideanSpace ℂ (Fin (d₁ D)))),
      (∀ b, (Δ D).d (T b) = R ((Δ D).d b)) ∧ (∀ b, (Δ D).d (LinearMap.adjoint T b) = R ((Δ D).d b)) ∧
      (∀ x, R (iA D x) = iA D (act D H x)) ∧ ∀ b, jj D (T b) = act D H (jj D b) := by
  let T : Module.End ℂ (EuclideanSpace ℂ (Fin (d₂ D))) :=
    (jB D).symm.toLinearEquiv.toLinearMap ∘ₗ ((act D H).restrict hB) ∘ₗ (jB D).toLinearEquiv.toLinearMap
  let R : Module.End ℂ (EuclideanSpace ℂ (Fin (d₁ D))) :=
    (iA D).toLinearEquiv.toLinearMap ∘ₗ act D H ∘ₗ (iA D).symm.toLinearEquiv.toLinearMap
  have hT (b) : jj D (T b) = act D H (jj D b) := by
    change ((jB D ((jB D).symm _) : B D) : E D) = _
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  have hR (x) : R (iA D x) = iA D (act D H x) := by
    change iA D (act D H ((iA D).symm (iA D x))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have adj : LinearMap.adjoint T = T := by
    refine ((LinearMap.eq_adjoint_iff T T).mpr fun x y => ?_).symm
    rw [← jj_inner, ← jj_inner, hT, hT, ← LinearMap.adjoint_inner_right, act_adj, hs]
  have c (b) : (Δ D).d (T b) = R ((Δ D).d b) := by
    rw [Δ_d, Δ_d, hR, hT, act_dL_B H (jj_mem b)]
  exact ⟨T, R, c, by rw [adj]; exact c, hR, hT⟩

/-- the boost along the third axis, turned by `R` -/
def Hu (R : E4 ≃ₗᵢ[ℝ] E4) (θ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Om R.symm * K θ * Om R

theorem K_star (t : ℝ) : (K (t * I))ᴴ = K (t * I) := by
  have a : conj (cos (t * I)) = cos (t * I) := by rw [← cos_conj]; simp
  have b : conj (sin (t * I)) = -sin (t * I) := by rw [← sin_conj, ← sin_neg]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K, Matrix.conjTranspose_apply, a, b]

theorem Hu_star (R : E4 ≃ₗᵢ[ℝ] E4) (t : ℝ) : (Hu R (t * I))ᴴ = Hu R (t * I) := by
  rw [Hu, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, K_star, Om_star, Om_star, R.symm_symm, Matrix.mul_assoc]

theorem Hu_act {D : ℕ} (R : E4 ≃ₗᵢ[ℝ] E4) (θ) (x : E D) :
    act D (Hu R θ) x = act D (Om R.symm) (act D (K θ) (act D (Om R) x)) := by rw [Hu, act_mul, act_mul]

theorem Hu_B {D : ℕ} (R : E4 ≃ₗᵢ[ℝ] E4) (θ) {x : E D} (hx : x ∈ B D) : act D (Hu R θ) x ∈ B D := by
  rw [Hu_act]; exact act_B _ (K_B _ (act_B _ hx))

theorem Hu_ev {D : ℕ} (R : E4 ≃ₗᵢ[ℝ] E4) (θ) {w : E4} (h0 : R w 0 = 0) (h3 : R w 3 = 0) :
    act D (Hu R θ) (e1 D w - m D) = e1 D w - m D := by
  have k : K θ *ᵥ cx (R w) = cx (R w) := by
    ext i; fin_cases i <;> simp [K, cx, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h3]
  rw [Hu_act, map_sub, map_sub, map_sub, act_m, K_m, act_m, act_e1]
  congr 1
  rw [e1, act_ten, k, Matrix.mulVec_zero]
  change act D _ (e1 D (R w)) = _
  rw [act_e1, R.symm_apply_apply]

/-- after `R`, the turned boost is the boost -/
theorem Hu_turn {D : ℕ} (R : E4 ≃ₗᵢ[ℝ] E4) (θ) (x : E D) :
    act D (Om R) (act D (Hu R θ) x) = act D (K θ) (act D (Om R) x) := by
  rw [Hu_act]
  have := act_inv D R.symm (act D (K θ) (act D (Om R) x))
  rwa [R.symm_symm] at this

end GoT.WardLib.SheetSpace
