import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Recon.Proof.Slab
import Recon.Proof.SpectralCut

/-! # A cyclic representation of `C(X)` is multiplication on `L²`

`X` is compact, `π` represents `C(X)` on `K` with the cyclic vector `Ω`. The functional `f ↦ ⟪Ω, π f Ω⟫` is positive, so it is a measure `m` (Riesz),
and `f ↦ π f Ω` extends to a unitary map `J` from `L²(X, m)` to `K` that takes multiplication by `f` to `π f`. -/

noncomputable section

open scoped InnerProductSpace Topology ComplexConjugate ENNReal CompactlySupported
open MeasureTheory Filter

namespace Recon.Spectral

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A real function as a complex function. -/
def cplx (f : C(X, ℝ)) : C(X, ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem inner_star (π : C(X, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)) (f g : C(X, ℂ)) (v w : K) : ⟪v, π (star f * g) w⟫_ℂ = ⟪π f v, π g w⟫_ℂ := by
  rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right]

theorem exists_measure (π : C(X, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) :
    ∃ m : Measure X, IsFiniteMeasure m ∧ m.Regular ∧ ∀ f : C(X, ℂ), ⟪Ω, π f Ω⟫_ℂ = ∫ x, f x ∂m := by
  let L : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (⟪Ω, π (cplx f.toContinuousMap) Ω⟫_ℂ).re
      map_add' := fun f g => by
        have : cplx (f + g).toContinuousMap = cplx f.toContinuousMap + cplx g.toContinuousMap := by ext x; simp [cplx]
        rw [this, map_add, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun c f => by
        have : cplx (c • f).toContinuousMap = (c : ℂ) • cplx f.toContinuousMap := by ext x; simp [cplx]
        rw [this, map_smul, ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]; rfl }
  have pos : ∀ f, 0 ≤ f → 0 ≤ L f := fun f hf => by
    have hf' (x : X) : 0 ≤ f x := hf x
    let g : C(X, ℂ) := cplx ⟨fun x => √(f x), by fun_prop⟩
    have : cplx f.toContinuousMap = star g * g := by
      ext x
      change ((f x : ℝ) : ℂ) = conj ((√(f x) : ℝ) : ℂ) * ((√(f x) : ℝ) : ℂ)
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf' x)]
    change 0 ≤ (⟪Ω, π (cplx f.toContinuousMap) Ω⟫_ℂ).re
    rw [this, inner_star]
    exact inner_self_nonneg (𝕜 := ℂ)
  let m := RealRMK.rieszMeasure pos
  haveI reg : m.Regular := by change (Content.measure _).Regular; infer_instance
  haveI fin : IsFiniteMeasure m := inferInstance
  have int (f : C(X, ℂ)) : Integrable f m := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have real (f : C(X, ℝ)) : ⟪Ω, π (cplx f) Ω⟫_ℂ = ((∫ x, f x ∂m : ℝ) : ℂ) := by
    have a : ∫ x, f x ∂m = (⟪Ω, π (cplx f) Ω⟫_ℂ).re := RealRMK.integral_rieszMeasure pos ⟨f, .of_compactSpace _⟩
    have s : star (cplx f) = cplx f := by ext x; exact Complex.conj_ofReal _
    have b : conj ⟪Ω, π (cplx f) Ω⟫_ℂ = ⟪Ω, π (cplx f) Ω⟫_ℂ := by
      have := inner_star π (cplx f) 1 Ω Ω
      rw [mul_one, s, map_one, ContinuousLinearMap.one_apply] at this
      rw [inner_conj_symm, ← this]
    rw [a, Complex.conj_eq_iff_re.1 b]
  refine ⟨m, fin, reg, fun f => ?_⟩
  let u : C(X, ℝ) := ⟨fun x => (f x).re, by fun_prop⟩
  let v : C(X, ℝ) := ⟨fun x => (f x).im, by fun_prop⟩
  have e : f = cplx u + Complex.I • cplx v := by
    ext x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  conv_lhs => rw [e]
  rw [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, real, real]
  have := integral_re_add_im (𝕜 := ℂ) (int f)
  rw [← this, mul_comm]; rfl

omit [T2Space X] in
theorem norm_toLp (π : C(X, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) {m : Measure X} [IsFiniteMeasure m]
    (h : ∀ f : C(X, ℂ), ⟪Ω, π f Ω⟫_ℂ = ∫ x, f x ∂m) (f : C(X, ℂ)) : ‖ContinuousMap.toLp 2 m ℂ f‖ = ‖π f Ω‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective ?_)
  have a := h (star f * f)
  rw [inner_star, inner_self_eq_norm_sq_to_K] at a
  rw [norm_sq]
  refine Eq.trans ?_ (a.symm.trans ?_)
  · rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m f] with x hx
    rw [hx]
    change _ = conj (f x) * f x
    rw [Complex.conj_mul']; push_cast; rfl
  · push_cast; rfl

/-- The unitary map from `L²(X, m)`. -/
theorem exists_iso (π : C(X, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) {m : Measure X} [IsFiniteMeasure m] [m.WeaklyRegular]
    (h : ∀ f : C(X, ℂ), ⟪Ω, π f Ω⟫_ℂ = ∫ x, f x ∂m) (dn : DenseRange fun f => π f Ω) :
    ∃ J : Lp ℂ 2 m ≃ₗᵢ[ℂ] K, ∀ f, J (ContinuousMap.toLp 2 m ℂ f) = π f Ω := by
  have hd := ContinuousMap.toLp_denseRange ℂ m ℂ (p := 2) (by norm_num)
  let F : C(X, ℂ) →ₗ[ℂ] K := { toFun := fun f => π f Ω, map_add' := fun f g => by simp, map_smul' := fun c f => by simp }
  obtain ⟨g, hg, -⟩ := exists_extend (ContinuousMap.toLp 2 m ℂ : C(X, ℂ) →L[ℂ] Lp ℂ 2 m).toLinearMap
    (by rw [LinearMap.range_coe]; exact hd) F zero_le_one fun f => by
      rw [one_mul]; exact (norm_toLp π Ω h f).ge
  have ng (v) : ‖g v‖ = ‖v‖ := by
    refine hd.induction_on (p := fun v => ‖g v‖ = ‖v‖) v (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    exact (congrArg norm (hg f)).trans (norm_toLp π Ω h f).symm
  let G : Lp ℂ 2 m →ₗᵢ[ℂ] K := ⟨g.toLinearMap, ng⟩
  have cl : IsClosed (Set.range G) := G.isometry.isClosedEmbedding.isClosed_range
  have su : Function.Surjective G := by
    rw [← Set.range_eq_univ, ← cl.closure_eq]
    have sub : (Set.range fun f => π f Ω) ⊆ Set.range G := by rintro _ ⟨f, rfl⟩; exact ⟨_, hg f⟩
    exact (Dense.mono sub dn).closure_eq
  exact ⟨LinearIsometryEquiv.ofSurjective G su, hg⟩

/-- `J` takes multiplication by `f` to `π f`. -/
theorem iso_mult (π : C(X, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) {m : Measure X} [IsFiniteMeasure m] [m.WeaklyRegular]
    (J : Lp ℂ 2 m ≃ₗᵢ[ℂ] K) (hJ : ∀ f, J (ContinuousMap.toLp 2 m ℂ f) = π f Ω) (f : C(X, ℂ)) (φ : Lp ℂ 2 m) :
    J.symm (π f (J φ)) =ᵐ[m] fun x => f x * φ x := by
  let B : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m := (J.symm.toContinuousLinearEquiv : K →L[ℂ] Lp ℂ 2 m) ∘L π f ∘L (J.toContinuousLinearEquiv : Lp ℂ 2 m →L[ℂ] K)
  have c (k : C(X, ℂ)) := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) m k
  have := mult_of_comm B (ContinuousMap.toLp 2 m ℂ f) (fun k => by
    have e : B (ContinuousMap.toLp 2 m ℂ k) = ContinuousMap.toLp 2 m ℂ (f * k) := by
      change J.symm (π f (J _)) = _
      refine J.injective ?_
      rw [J.apply_symm_apply, hJ, hJ, map_mul]; rfl
    rw [e]
    filter_upwards [c f, c (f * k)] with x a b
    rw [a, b, mul_comm]; rfl) φ
  refine EventuallyEq.trans this ?_
  filter_upwards [c f] with x a
  rw [a, mul_comm]

/-- An operator that commutes with `C(X)` commutes with the multiplication by indicators. -/
theorem iso_comm (π : C(X, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) {m : Measure X} [IsFiniteMeasure m] [m.WeaklyRegular]
    (J : Lp ℂ 2 m ≃ₗᵢ[ℂ] K) (hJ : ∀ f, J (ContinuousMap.toLp 2 m ℂ f) = π f Ω) (b : K →L[ℂ] K) (hb : ∀ f v, b (π f v) = π f (b v))
    {S : Set X} (hS : MeasurableSet S) (v : K) : b (J (cut m S (J.symm v))) = J (cut m S (J.symm (b v))) := by
  let B : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m := (J.symm.toContinuousLinearEquiv : K →L[ℂ] Lp ℂ 2 m) ∘L b ∘L (J.toContinuousLinearEquiv : Lp ℂ 2 m →L[ℂ] K)
  have := cut_comm B (J.symm (b Ω)) (fun f => by
    have e : B (ContinuousMap.toLp 2 m ℂ f) = J.symm (π f (J (J.symm (b Ω)))) := by
      change J.symm (b (J _)) = _
      rw [hJ, hb, J.apply_symm_apply]
    rw [e]
    exact iso_mult π Ω J hJ f _) hS (J.symm v)
  have t : J.symm (b (J (cut m S (J.symm v)))) = cut m S (J.symm (b (J (J.symm v)))) := this
  rw [J.apply_symm_apply] at t
  rw [← t, J.apply_symm_apply]

end Recon.Spectral
