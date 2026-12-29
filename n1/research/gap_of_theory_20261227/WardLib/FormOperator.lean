import Mathlib
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT

/-- A linear map bounded by a dense one extends (newer Mathlib: `LinearMap.extendOfNorm`). -/
theorem WardLib.extend_dense {D K F : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (g : D →ₗ[ℂ] K) (dg : DenseRange g) (A : D →ₗ[ℂ] F)
    {M : ℝ} (M0 : 0 ≤ M) (h : ∀ x, ‖A x‖ ≤ M * ‖g x‖) :
    ∃ A' : K →L[ℂ] F, (∀ x, A' (g x) = A x) ∧ ‖A'‖ ≤ M := by
  have k : LinearMap.ker g ≤ LinearMap.ker A := fun x hx => by
    have := h x
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  let l : LinearMap.range g →ₗ[ℂ] F := (LinearMap.ker g).liftQ A k ∘ₗ g.quotKerEquivRange.symm.toLinearMap
  have hl (x : D) : l ⟨g x, x, rfl⟩ = A x := by
    have : g.quotKerEquivRange.symm ⟨g x, x, rfl⟩ = (LinearMap.ker g).mkQ x :=
      g.quotKerEquivRange_symm_apply_image x _
    change (LinearMap.ker g).liftQ A k (g.quotKerEquivRange.symm ⟨g x, x, rfl⟩) = _
    rw [this]; exact Submodule.liftQ_apply _ _ _
  let f : LinearMap.range g →L[ℂ] F := l.mkContinuous M (by rintro ⟨_, x, rfl⟩; rw [hl]; exact h x)
  let e : LinearMap.range g →L[ℂ] K := (LinearMap.range g).subtypeL
  have de : DenseRange e := by
    have : Set.range e = Set.range g := by ext; simp [e]
    rw [DenseRange, this]; exact dg
  have ue : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  refine ⟨f.extend e de ue, fun x => ?_, ?_⟩
  · exact (ContinuousLinearMap.extend_eq f e de ue ⟨g x, x, rfl⟩).trans (hl x)
  · have := ContinuousLinearMap.opNorm_extend_le f (e := e) (N := 1) de fun x => by simp [e]
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans (l.mkContinuous_norm_le M0 _)

/-- A sesquilinear form bounded by `M ‖G x‖ ‖G y‖` is an operator of norm `≤ M` between the `G x`. -/
theorem WardLib.form_op {D H : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : D →ₗ[ℂ] H) (B : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ x y, ‖B x y‖ ≤ M * ‖G x‖ * ‖G y‖) :
    ∃ R : H →L[ℂ] H, ‖R‖ ≤ M ∧ ∀ x y, B x y = ⟪G x, R (G y)⟫_ℂ := by
  let K : Submodule ℂ H := (LinearMap.range G).topologicalClosure
  have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace K := hK.completeSpace_coe
  let g : D →ₗ[ℂ] K := G.codRestrict K fun x => Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have gn (x) : ‖g x‖ = ‖G x‖ := rfl
  have dg : DenseRange g := by
    intro k
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (show (k : H) ∈ closure (LinearMap.range G : Set H) from k.2) ε hε
    exact ⟨x, hx⟩
  -- for each `y` the functional `x ↦ B x y`
  have key (y : D) : ∃ a : K, (∀ x, B x y = ⟪g x, a⟫_ℂ) ∧ ‖a‖ ≤ M * ‖G y‖ := by
    let l : D →ₗ[ℂ] ℂ :=
      { toFun := fun x => conj (B x y), map_add' := by simp, map_smul' := by simp }
    have hl : ∀ x, ‖l x‖ ≤ (M * ‖G y‖) * ‖g x‖ := fun x => by
      change ‖conj (B x y)‖ ≤ _
      rw [RCLike.norm_conj, gn]; linarith [h x y]
    obtain ⟨l', e, b⟩ := WardLib.extend_dense g dg l (by positivity) hl
    refine ⟨(InnerProductSpace.toDual ℂ K).symm l', fun x => ?_, ?_⟩
    · rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply, e]
      exact (conj_conj _).symm
    · rwa [LinearIsometryEquiv.norm_map]
  choose a ha hb using key
  have uniq (u v : K) (e : ∀ x, ⟪g x, u⟫_ℂ = ⟪g x, v⟫_ℂ) : u = v := by
    have : (fun k : K => ⟪k, u⟫_ℂ) = fun k => ⟪k, v⟫_ℂ :=
      dg.equalizer (by fun_prop) (by fun_prop) (funext e)
    exact ext_inner_left ℂ fun k => congrFun this k
  let A : D →ₗ[ℂ] K :=
    { toFun := a
      map_add' := fun x y => uniq _ _ fun z => by rw [inner_add_right, ← ha, ← ha, ← ha, map_add]
      map_smul' := fun c x => uniq _ _ fun z => by
        rw [RingHom.id_apply, inner_smul_right, ← ha, ← ha, map_smul, smul_eq_mul] }
  have hA : ∀ y, ‖A y‖ ≤ M * ‖g y‖ := hb
  obtain ⟨A', eA, bA⟩ := WardLib.extend_dense g dg A M0 hA
  refine ⟨K.subtypeL.comp (A'.comp K.orthogonalProjection), ContinuousLinearMap.opNorm_le_bound _ M0 fun v => ?_,
    fun x y => ?_⟩
  · refine (A'.le_opNorm _).trans ?_
    gcongr
    exact (K.orthogonalProjection.le_opNorm v).trans (by
      simpa using mul_le_mul_of_nonneg_right (K.orthogonalProjection_norm_le) (norm_nonneg v))
  · have p : K.orthogonalProjection (G y) = g y := K.orthogonalProjection_mem_subspace_eq_self (g y)
    change _ = ⟪G x, (A' (K.orthogonalProjection (G y)) : H)⟫_ℂ
    rw [p, eA]
    exact ha y x

/-- The same for a limit of forms that obey the bound up to `s`. -/
theorem WardLib.limit_op {D H : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : D →ₗ[ℂ] H) (L : ℕ → D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ) (B : D → D → ℂ) {M : ℝ} (M0 : 0 ≤ M)
    (l : ∀ x y, Tendsto (fun j => L j x y) atTop (𝓝 (B x y)))
    (h : ∀ x y, ∀ s > 0, ∀ᶠ j in atTop, ‖L j x y‖ ≤ M * ‖G x‖ * ‖G y‖ + s) :
    ∃ R : H →L[ℂ] H, ‖R‖ ≤ M ∧ ∀ x y, B x y = ⟪G x, R (G y)⟫_ℂ := by
  let B' : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) B
    (fun x x' y => tendsto_nhds_unique (l _ _) (by simpa using (l x y).add (l x' y)))
    (fun c x y => tendsto_nhds_unique (l _ _) (by simpa using (l x y).const_mul (conj c)))
    (fun x y y' => tendsto_nhds_unique (l _ _) (by simpa using (l x y).add (l x y')))
    (fun c x y => tendsto_nhds_unique (l _ _) (by simpa using (l x y).const_mul c))
  refine WardLib.form_op G B' M0 fun x y => le_of_forall_pos_le_add fun s hs => ?_
  exact le_of_tendsto (l x y).norm (h x y s hs)

end GoT
#print axioms GoT.WardLib.limit_op
