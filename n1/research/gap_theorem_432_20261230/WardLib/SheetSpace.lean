import WardLib.SphereMean
import WardLib.Tens
import WardLib.Turn

noncomputable section

open scoped ComplexConjugate InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

/-! The space of one-form tests on the sphere of directions: tensors `ten D (1, w, η)` of real orthonormal pairs,
the action of rotations and of the complex rotations of the `(0,3)` plane, and the mean over the sphere. Used by T10. -/

namespace GoT.WardLib.SheetSpace

open Tens GoT.WardProof GoT.WardProof.SphereMean

theorem sum_euc {ι κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜] (f : κ → EuclideanSpace 𝕜 ι) (i : ι) : (∑ j, f j) i = ∑ j, f j i :=
  map_sum (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) f _

/-- a real vector as a complex one -/
def cx (w : E4) : Fin 4 → ℂ := fun μ => (w μ : ℂ)

def e1 (D : ℕ) (w : E4) : E D := ten D (pt (cx w) 0)

def e2 (D : ℕ) (w η : E4) : E D := ten D (pt (cx w) (cx η))

/-- the span of the tensors of orthonormal pairs -/
def B (D : ℕ) : Submodule ℂ (E D) :=
  Submodule.span ℂ {x | ∃ w η : E4, ‖w‖ = 1 ∧ ‖η‖ = 1 ∧ ⟪w, η⟫_ℝ = 0 ∧ x = e2 D w η}

theorem e2_mem {D : ℕ} {w η : E4} (a : ‖w‖ = 1) (b : ‖η‖ = 1) (o : ⟪w, η⟫_ℝ = 0) : e2 D w η ∈ B D :=
  Submodule.subset_span ⟨w, η, a, b, o, rfl⟩

/-! ### products -/

theorem big_mul (H K : Matrix (Fin 4) (Fin 4) ℂ) : big (H * K) = big H * big K := by
  ext i j
  rcases i with _ | a | a <;> rcases j with _ | b | b <;>
    simp [big, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type]

theorem act_mul (D : ℕ) (H K : Matrix (Fin 4) (Fin 4) ℂ) (x : E D) : act D (H * K) x = act D H (act D K x) := by
  ext i
  have e (i' : Fin D → Idx) : mat D (H * K) i i' = ∑ k, mat D H i k * mat D K k i' := by
    simp only [mat, big_mul, Matrix.mul_apply, ← Finset.prod_mul_distrib]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [act_apply, e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => mul_assoc _ _ _

theorem act_one (D : ℕ) (x : E D) : act D 1 x = x := by
  have b : big 1 = 1 := by
    ext i j
    rcases i with _ | a | a <;> rcases j with _ | b | b <;> simp [big, Matrix.one_apply]
  have : mat D 1 = 1 := by
    ext i j
    simp only [mat, b, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  ext i
  rw [act_apply, this]
  simp [Matrix.one_apply]

/-! ### real rotations -/

/-- the matrix of an isometry -/
def Om (R : E4 ≃ₗᵢ[ℝ] E4) : Matrix (Fin 4) (Fin 4) ℂ := fun i j => (R (EuclideanSpace.single j 1) i : ℂ)

theorem Om_cx (R : E4 ≃ₗᵢ[ℝ] E4) (w : E4) : Om R *ᵥ cx w = cx (R w) := by
  ext i
  have : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; rw [sum_euc]; simp [PiLp.single_apply]
  conv_rhs => rw [cx, this]
  simp only [Matrix.mulVec, dotProduct, Om, cx, map_sum, map_smul]
  rw [sum_euc]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

theorem Om_star (R : E4 ≃ₗᵢ[ℝ] E4) : (Om R)ᴴ = Om R.symm := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Om]
  have a : (R (EuclideanSpace.single i 1)) j = ⟪(EuclideanSpace.single j 1 : E4), R (EuclideanSpace.single i 1)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  have b : (R.symm (EuclideanSpace.single j 1)) i = ⟪(EuclideanSpace.single i 1 : E4), R.symm (EuclideanSpace.single j 1)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [a, b, ← R.inner_map_map (EuclideanSpace.single i 1), R.apply_symm_apply, real_inner_comm]
  simp

theorem Om_inv (R : E4 ≃ₗᵢ[ℝ] E4) : Om R.symm * Om R = 1 := by
  ext i j
  have k := congrFun (Om_cx R.symm (R (EuclideanSpace.single j 1))) i
  rw [R.symm_apply_apply] at k
  rw [Matrix.mul_apply]
  refine k.trans ?_
  simp only [cx, PiLp.single_apply, Matrix.one_apply]; split_ifs <;> simp

theorem act_inv (D : ℕ) (R : E4 ≃ₗᵢ[ℝ] E4) (x : E D) : act D (Om R.symm) (act D (Om R) x) = x := by
  rw [← act_mul, Om_inv, act_one]

theorem act_e2 (D : ℕ) (R : E4 ≃ₗᵢ[ℝ] E4) (w η : E4) : act D (Om R) (e2 D w η) = e2 D (R w) (R η) := by
  rw [e2, act_ten, Om_cx, Om_cx]; rfl

theorem act_e1 (D : ℕ) (R : E4 ≃ₗᵢ[ℝ] E4) (w : E4) : act D (Om R) (e1 D w) = e1 D (R w) := by
  rw [e1, act_ten, Om_cx, Matrix.mulVec_zero]; rfl

theorem act_B {D : ℕ} (R : E4 ≃ₗᵢ[ℝ] E4) {x : E D} (hx : x ∈ B D) : act D (Om R) x ∈ B D := by
  have : B D ≤ (B D).comap (act D (Om R)) := Submodule.span_le.mpr (by
    rintro _ ⟨w, η, a, b, o, rfl⟩
    change act D (Om R) (e2 D w η) ∈ B D
    rw [act_e2]
    exact e2_mem (by simpa) (by simpa) (by rw [R.inner_map_map, o]))
  exact this hx

theorem act_dL_B {D : ℕ} (H : Matrix (Fin 4) (Fin 4) ℂ) {x : E D} (hx : x ∈ B D) :
    act D H (dL D x) = dL D (act D H x) := by
  have : B D ≤ LinearMap.eqLocus ((act D H).comp (dL D)) ((dL D).comp (act D H)) := Submodule.span_le.mpr (by
    rintro _ ⟨w, η, a, b, o, rfl⟩
    exact act_dL D H _ _)
  exact this hx

/-! ### the mean -/

theorem cont_e1 (D : ℕ) : Continuous fun w : E4 => e1 D w := by
  refine (cont_ten D).comp (Continuous.prodMk (continuous_pi fun μ => ?_) continuous_const)
  exact continuous_ofReal.comp (by fun_prop)

def m (D : ℕ) : E D := ∫ w : S3, e1 D w ∂ν

theorem int_e1 (D : ℕ) : Integrable (fun w : S3 => e1 D w) ν :=
  ((cont_e1 D).comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem lin_m {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (ℓ : E D →ₗ[ℂ] V) :
    ℓ (m D) = ∫ w : S3, ℓ (e1 D w) ∂ν :=
  ((LinearMap.toContinuousLinearMap ℓ).integral_comp_comm (int_e1 D)).symm

theorem act_m (D : ℕ) (R : E4 ≃ₗᵢ[ℝ] E4) : act D (Om R) (m D) = m D := by
  ext i
  let p : E D →ₗ[ℂ] ℂ := PiLp.projₗ 2 _ i
  change (p.comp (act D (Om R))) (m D) = p (m D)
  rw [lin_m, lin_m]
  simp only [LinearMap.comp_apply, act_e1]
  exact Turn.average_sph R fun w => p (e1 D w)

/-! ### complex rotations of the `(0,3)` plane -/

def K (θ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![cos θ, 0, 0, -sin θ; 0, 1, 0, 0; 0, 0, 1, 0; sin θ, 0, 0, cos θ]

theorem K_real (θ : ℝ) : ∃ R : E4 ≃ₗᵢ[ℝ] E4, Om R = K θ := by
  let L : E4 →ₗ[ℝ] E4 :=
    { toFun := fun w => !₂[Real.cos θ * w 0 - Real.sin θ * w 3, w 1, w 2, Real.sin θ * w 0 + Real.cos θ * w 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let R : E4 →ₗᵢ[ℝ] E4 := ⟨L, fun w => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [L, Fin.sum_univ_four]
    linear_combination (w 0 ^ 2 + w 3 ^ 2) * Real.sin_sq_add_cos_sq θ⟩
  refine ⟨R.toLinearIsometryEquiv rfl, ?_⟩
  ext i j
  change ((L (EuclideanSpace.single j 1) i : ℝ) : ℂ) = _
  fin_cases i <;> fin_cases j <;> simp [L, K]

theorem entire (D : ℕ) (x : E D) (φ : E D →ₗ[ℂ] ℂ) : Differentiable ℂ fun θ => φ (act D (K θ) x) := by
  have a (i : Fin D → Idx) : Differentiable ℂ fun θ => act D (K θ) x i := by
    simp only [act_apply, mat]
    refine Differentiable.fun_sum fun i' _ => Differentiable.mul_const (Differentiable.fun_finsetProd fun j _ => ?_) _
    rcases i j with _ | a | a <;> rcases i' j with _ | b | b <;> simp only [big] <;>
      first | exact differentiable_const _ | (fin_cases a <;> fin_cases b <;> simp [K])
  have : (fun θ => φ (act D (K θ) x)) = fun θ => ∑ i, act D (K θ) x i * φ (EuclideanSpace.single i 1) := by
    funext θ
    conv_lhs => rw [show act D (K θ) x = ∑ i, act D (K θ) x i • EuclideanSpace.single i (1 : ℂ) by
      ext k
      rw [sum_euc]; simp [PiLp.single_apply]]
    simp
  rw [this]
  exact Differentiable.fun_sum fun i _ => (a i).mul_const _

theorem continue_real {D : ℕ} {x : E D} {φ : E D →ₗ[ℂ] ℂ} {c : ℂ} (h : ∀ θ : ℝ, φ (act D (K θ) x) = c) (θ : ℂ) :
    φ (act D (K θ) x) = c := by
  have a : AnalyticOnNhd ℂ (fun θ => φ (act D (K θ) x)) Set.univ := (entire D x φ).differentiableOn.analyticOnNhd isOpen_univ
  have b : AnalyticOnNhd ℂ (fun _ : ℂ => c) Set.univ := analyticOnNhd_const
  refine a.eqOn_of_preconnected_of_frequently_eq b isPreconnected_univ (Set.mem_univ 0) ?_ (Set.mem_univ θ)
  have t : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa [Function.comp_def] using this
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ofReal_eq_zero]; positivity
  exact t.frequently (Frequently.of_forall fun n => h _)

theorem K_B {D : ℕ} (θ : ℂ) {x : E D} (hx : x ∈ B D) : act D (K θ) x ∈ B D := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  refine continue_real (φ := φ ∘ₗ (B D).mkQ) (fun θ => ?_) θ
  obtain ⟨R, hR⟩ := K_real θ
  have := (Submodule.Quotient.mk_eq_zero (B D)).mpr (act_B R hx)
  change φ (Submodule.Quotient.mk _) = 0
  rw [← hR, this, map_zero]

theorem K_m (D : ℕ) (θ : ℂ) : act D (K θ) (m D) = m D := by
  ext i
  refine continue_real (φ := PiLp.projₗ 2 _ i) (fun θ => ?_) θ
  obtain ⟨R, hR⟩ := K_real θ
  rw [← hR, act_m]; rfl

end GoT.WardLib.SheetSpace
