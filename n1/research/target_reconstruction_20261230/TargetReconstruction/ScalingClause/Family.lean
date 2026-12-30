import Mathlib

/-! # Integrals of families of Schwartz functions

`exists_integral`: the integral of a continuous family with integrable seminorms is a Schwartz function, and continuous functionals commute with it.
`continuous_translate`: a translated Schwartz function depends continuously on the translation.

The first part is the text of `SchwartzKernel` (`n1/research/schwartz_kernel_20261230`) and of `Recon.Proof.FamilyIntegral`
(`n1/research/reconstruction_leaves_20261230`), moved from Lean 4.19. The proof for translations follows `SchwartzTranslationContinuity.lean` in
`n1/research/overlap_step18_lean_20261230/hilbert`. -/

namespace TargetReconstruction.Scaling
open scoped ContDiff SchwartzMap Topology BoundedContinuousFunction
open MeasureTheory Filter
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The supremum of the seminorms with weight and order at most `m`. -/
def sn (m : ℕ) : Seminorm ℂ 𝓢(V, ℂ) := (Finset.Iic (m, m)).sup (schwartzSeminormFamily ℂ V ℂ)

theorem sn_nonneg (m : ℕ) (f : 𝓢(V, ℂ)) : 0 ≤ sn m f := apply_nonneg _ _

theorem sn_mono {m n : ℕ} (h : m ≤ n) (f : 𝓢(V, ℂ)) : sn m f ≤ sn n f :=
  Finset.sup_mono (f := schwartzSeminormFamily ℂ V ℂ) (Finset.Iic_subset_Iic.mpr (Prod.mk_le_mk.mpr ⟨h, h⟩)) f

theorem pow_le_sn {m k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (f : 𝓢(V, ℂ)) (x : V) :
    (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ 2 ^ m * sn m f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (m, m)) hk hn f x

theorem le_sn {m k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (f : 𝓢(V, ℂ)) (x : V) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ sn m f :=
  (SchwartzMap.le_seminorm ℂ k n f x).trans
    (Finset.le_sup (f := schwartzSeminormFamily ℂ V ℂ) (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hk, hn⟩)) f)

theorem norm_iteratedFDeriv_le_sn {m n : ℕ} (hn : n ≤ m) (f : 𝓢(V, ℂ)) (x : V) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ sn m f := by simpa using le_sn (Nat.zero_le m) hn f x

theorem norm_le_sn (m : ℕ) (f : 𝓢(V, ℂ)) (x : V) : ‖f x‖ ≤ sn m f := by
  simpa using norm_iteratedFDeriv_le_sn (Nat.zero_le m) f x

theorem sn_le {m : ℕ} {f : 𝓢(V, ℂ)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k ≤ m, ∀ n ≤ m, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ B) : sn m f ≤ B :=
  Seminorm.finset_sup_apply_le hB fun p hp => by
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp hp)
    exact SchwartzMap.seminorm_le_bound ℂ p.1 p.2 f hB (h _ h1 _ h2)

theorem continuous_sn (m : ℕ) : Continuous (sn (V := V) m) := by
  refine Seminorm.continuous_of_le (p := sn m) (q := ∑ i ∈ Finset.Iic (m, m), schwartzSeminormFamily ℂ V ℂ i) ?_
    (Seminorm.finset_sup_le_sum _ _)
  have e : ⇑(∑ i ∈ Finset.Iic (m, m), schwartzSeminormFamily ℂ V ℂ i) =
      fun f => ∑ i ∈ Finset.Iic (m, m), schwartzSeminormFamily ℂ V ℂ i f := by
    ext f; simp
  rw [e]
  exact continuous_finsetSum _ fun i _ => (schwartz_withSeminorms ℂ V ℂ).continuous_seminorm i

theorem sup_le_sn (s : Finset (ℕ × ℕ)) : ∃ m, ∀ f : 𝓢(V, ℂ), s.sup (schwartzSeminormFamily ℂ V ℂ) f ≤ sn m f := by
  refine ⟨s.sup fun p => max p.1 p.2, fun f => Seminorm.finset_sup_apply_le (sn_nonneg _ _) fun p hp => ?_⟩
  have h := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  exact Finset.le_sup (f := schwartzSeminormFamily ℂ V ℂ)
    (Finset.mem_Iic.mpr (Prod.le_def.mpr ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩)) f

/-- A continuous seminorm is bounded by one `sn m`. -/
theorem exists_sn (q : Seminorm ℂ 𝓢(V, ℂ)) (hq : Continuous q) : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ f, q f ≤ C * sn m f := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ) q hq
  obtain ⟨m, hm⟩ := sup_le_sn (V := V) s
  exact ⟨C, m, C.2, fun f => (h f).trans (mul_le_mul_of_nonneg_left (hm f) C.2)⟩

theorem exists_sn_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (L : 𝓢(V, ℂ) →L[ℂ] F) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ f, ‖L f‖ ≤ C * sn m f :=
  exists_sn ((normSeminorm ℂ F).comp L.toLinearMap) (continuous_norm.comp L.continuous)

/-- A linear map into a normed space that is bounded by one `sn m`. -/
def clmOf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ) (m : ℕ) (hC : 0 ≤ C)
    (h : ∀ f, ‖A f‖ ≤ C * sn m f) : 𝓢(V, ℂ) →L[ℂ] F :=
  SchwartzMap.mkCLMtoNormedSpace A A.map_add A.map_smul ⟨Finset.Iic (m, m), C, hC, h⟩

@[simp] theorem clmOf_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ) (m : ℕ) (hC h)
    (f : 𝓢(V, ℂ)) : clmOf A C m hC h f = A f := rfl

/-! ## Schwartz functions inside a Banach space -/

/-- Values of the `n`-th derivative. -/
abbrev MM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ

instance (n : ℕ) : NormedAddCommGroup (MM V n) := inferInstance
instance (n : ℕ) : NormedSpace ℂ (MM V n) := inferInstance
instance (n : ℕ) : NormedSpace ℝ (MM V n) := inferInstance
instance (n : ℕ) : CompleteSpace (MM V n) := inferInstance

/-- Bounded continuous weighted derivatives up to order and weight `m`. -/
def Jets (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) := (p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2

instance (m : ℕ) : NormedAddCommGroup (Jets V m) := inferInstanceAs (NormedAddCommGroup ((p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2))
instance (m : ℕ) : NormedSpace ℂ (Jets V m) := inferInstanceAs (NormedSpace ℂ ((p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2))
instance (m : ℕ) : CompleteSpace (Jets V m) := inferInstanceAs (CompleteSpace ((p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2))

theorem jet_bound {m : ℕ} (p : Finset.Iic (m, m)) (f : 𝓢(V, ℂ)) (x : V) :
    ‖(‖x‖ ^ p.1.1 : ℝ) • (iteratedFDeriv ℝ p.1.2 f x : MM V p.1.2)‖ ≤ sn m f := by
  obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp p.2)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact le_sn h1 h2 f x

/-- The weighted derivatives of a Schwartz function. -/
def jet (m : ℕ) (f : 𝓢(V, ℂ)) : Jets V m := fun p =>
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (‖x‖ ^ p.1.1 : ℝ) • (iteratedFDeriv ℝ p.1.2 f x : MM V p.1.2))
    ((continuous_norm.pow _).smul ((f.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)))
    (sn m f) (jet_bound p f)

/-- Evaluation of one weighted derivative at a point. -/
def ev (m : ℕ) (p : Finset.Iic (m, m)) (x : V) : Jets V m →L[ℂ] MM V p.1.2 :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun p : Finset.Iic (m, m) => V →ᵇ MM V p.1.2) p)

theorem ev_jet (m : ℕ) (f : 𝓢(V, ℂ)) (p : Finset.Iic (m, m)) (x : V) :
    ev m p x (jet m f) = (‖x‖ ^ p.1.1 : ℝ) • (iteratedFDeriv ℝ p.1.2 f x : MM V p.1.2) := rfl

theorem Jets.ext {m : ℕ} {u v : Jets V m} (h : ∀ p x, ev m p x u = ev m p x v) : u = v :=
  funext fun p => BoundedContinuousFunction.ext fun x => h p x

theorem norm_ev_le (m : ℕ) (p : Finset.Iic (m, m)) (x : V) (u : Jets V m) : ‖ev m p x u‖ ≤ ‖u‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm (u p) x).trans
    (norm_le_pi_norm (f := (u : (p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2)) p)

theorem norm_jet_le (m : ℕ) (f : 𝓢(V, ℂ)) : ‖jet m f‖ ≤ sn m f :=
  (pi_norm_le_iff_of_nonneg (x := (jet m f : (p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2)) (sn_nonneg m f)).mpr
    fun p => (BoundedContinuousFunction.norm_le (sn_nonneg m f)).mpr (jet_bound p f)

theorem sn_le_norm_jet (m : ℕ) (f : 𝓢(V, ℂ)) : sn m f ≤ ‖jet m f‖ := by
  refine sn_le (norm_nonneg _) fun k hk n hn x => ?_
  have h := norm_ev_le m ⟨(k, n), Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hk, hn⟩)⟩ x (jet m f)
  rwa [ev_jet, norm_smul, Real.norm_of_nonneg (by positivity)] at h

theorem jet_add (m : ℕ) (f h : 𝓢(V, ℂ)) : jet m (f + h) = jet m f + jet m h := Jets.ext fun p x => by
  have e : ((f + h : 𝓢(V, ℂ)) : V → ℂ) = (f : V → ℂ) + h := rfl
  rw [map_add, ev_jet, ev_jet, ev_jet, e, iteratedFDeriv_add_apply (f.smooth _).contDiffAt (h.smooth _).contDiffAt, smul_add]

theorem jet_smul (m : ℕ) (c : ℂ) (f : 𝓢(V, ℂ)) : jet m (c • f) = c • jet m f := Jets.ext fun p x => by
  have e : ((c • f : 𝓢(V, ℂ)) : V → ℂ) = c • (f : V → ℂ) := rfl
  rw [map_smul, ev_jet, ev_jet, e, iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt, smul_comm]

/-- The embedding as a continuous linear map. -/
def J (m : ℕ) : 𝓢(V, ℂ) →L[ℂ] Jets V m :=
  clmOf { toFun := jet m, map_add' := jet_add m, map_smul' := jet_smul m } 1 m zero_le_one
    fun f => (norm_jet_le m f).trans (one_mul _).ge

theorem J_apply (m : ℕ) (f : 𝓢(V, ℂ)) : J m f = jet m f := rfl

/-! ## Integrals -/

section Integral
variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

/-- The integral of a function with values in a closed subspace lies in the subspace. -/
theorem integral_mem_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (S : Submodule ℂ E)
    (hS : IsClosed (S : Set E)) (φ : A → E) (hφ : Integrable φ μ) (h : ∀ a, φ a ∈ S) : ∫ a, φ a ∂μ ∈ S := by
  haveI := hS
  let q : E →L[ℂ] E ⧸ S := S.mkQ.mkContinuous 1 fun x => by simpa using Submodule.Quotient.norm_mk_le S x
  have e : ∀ x, q x = 0 ↔ x ∈ S := fun x => Submodule.Quotient.mk_eq_zero S
  rw [← e, ← q.integral_comp_comm hφ]
  simp [(e _).mpr (h _)]

/-- Derivatives of an integral of Schwartz functions whose seminorms are integrable. -/
theorem iteratedFDeriv_integral (G : A → 𝓢(V, ℂ)) (f : 𝓢(V, ℂ)) (hf : ∀ x, f x = ∫ a, G a x ∂μ)
    (hm : ∀ n x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (G a) x) μ) (hi : ∀ m, Integrable (fun a => sn m (G a)) μ)
    (n : ℕ) (x : V) : iteratedFDeriv ℝ n f x = ∫ a, iteratedFDeriv ℝ n (G a) x ∂μ := by
  have int (n : ℕ) (x : V) : Integrable (fun a => (iteratedFDeriv ℝ n (G a) x : MM V n)) μ :=
    (hi n).mono' (hm n x) (Eventually.of_forall fun a => norm_iteratedFDeriv_le_sn le_rfl _ x)
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hf]
    exact ((continuousMultilinearCurryFin0 ℝ V ℂ).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
  | succ n ih =>
    set e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ) with he
    have s (h : 𝓢(V, ℂ)) (x : V) : iteratedFDeriv ℝ (n + 1) h x = e.symm (fderiv ℝ (iteratedFDeriv ℝ n h) x) := by
      rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    have s' (h : 𝓢(V, ℂ)) (x : V) : fderiv ℝ (iteratedFDeriv ℝ n h) x = e (iteratedFDeriv ℝ (n + 1) h x) := by
      rw [s, LinearIsometryEquiv.apply_symm_apply]
    have d := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := x)
      (F := fun x a => iteratedFDeriv ℝ n (G a) x) (F' := fun x a => fderiv ℝ (iteratedFDeriv ℝ n (G a)) x)
      (bound := fun a => sn (n + 1) (G a)) (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun x => hm n x) (int n x)
      (by simp_rw [s']; exact e.continuous.comp_aestronglyMeasurable (hm (n + 1) x))
      (Eventually.of_forall fun a y _ => by
        show ‖fderiv ℝ (iteratedFDeriv ℝ n (G a)) y‖ ≤ sn (n + 1) (G a)
        rw [s', LinearIsometryEquiv.norm_map]; exact norm_iteratedFDeriv_le_sn le_rfl _ y)
      (hi (n + 1))
      (Eventually.of_forall fun a y _ =>
        (((G a).smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n) y).hasFDerivAt)
    rw [s, show iteratedFDeriv ℝ n f = fun x => ∫ a, iteratedFDeriv ℝ n (G a) x ∂μ from funext ih, d.fderiv]
    simp_rw [s]
    exact (e.symm.toLinearIsometry.integral_comp_comm _).symm

theorem integrable_jet (G : A → 𝓢(V, ℂ)) (hm : ∀ n x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (G a) x) μ)
    (hi : ∀ m, Integrable (fun a => sn m (G a)) μ) (n : ℕ) (x : V) : Integrable (fun a => (iteratedFDeriv ℝ n (G a) x : MM V n)) μ :=
  (hi n).mono' (hm n x) (Eventually.of_forall fun _ => norm_iteratedFDeriv_le_sn le_rfl _ x)

theorem hasFDerivAt_family (G : A → 𝓢(V, ℂ)) (hm : ∀ n x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (G a) x) μ)
    (hi : ∀ m, Integrable (fun a => sn m (G a)) μ) (n : ℕ) (x : V) :
    HasFDerivAt (fun x => ∫ a, iteratedFDeriv ℝ n (G a) x ∂μ) (∫ a, fderiv ℝ (iteratedFDeriv ℝ n (G a)) x ∂μ) x := by
  set e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ) with he
  have s' (h : 𝓢(V, ℂ)) (x : V) : fderiv ℝ (iteratedFDeriv ℝ n h) x = e (iteratedFDeriv ℝ (n + 1) h x) := by
    rw [iteratedFDeriv_succ_eq_comp_left]; exact (e.apply_symm_apply _).symm
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := x)
    (F := fun x a => iteratedFDeriv ℝ n (G a) x) (F' := fun x a => fderiv ℝ (iteratedFDeriv ℝ n (G a)) x)
    (bound := fun a => sn (n + 1) (G a)) (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun x => hm n x) (integrable_jet G hm hi n x)
    (by simp_rw [s']; exact e.continuous.comp_aestronglyMeasurable (hm (n + 1) x))
    (Eventually.of_forall fun a y _ => by
      show ‖fderiv ℝ (iteratedFDeriv ℝ n (G a)) y‖ ≤ sn (n + 1) (G a)
      rw [s', LinearIsometryEquiv.norm_map]; exact norm_iteratedFDeriv_le_sn le_rfl _ y)
    (hi (n + 1))
    (Eventually.of_forall fun a y _ =>
      (((G a).smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n) y).hasFDerivAt)

theorem iteratedFDeriv_family (G : A → 𝓢(V, ℂ)) (hm : ∀ n x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (G a) x) μ)
    (hi : ∀ m, Integrable (fun a => sn m (G a)) μ) (n : ℕ) (x : V) :
    iteratedFDeriv ℝ n (fun x => ∫ a, G a x ∂μ) x = ∫ a, iteratedFDeriv ℝ n (G a) x ∂μ := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ V ℂ).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
  | succ n ih =>
    set e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ) with he
    have s (h : V → ℂ) (x : V) : iteratedFDeriv ℝ (n + 1) h x = e.symm (fderiv ℝ (iteratedFDeriv ℝ n h) x) := by
      rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    rw [s, funext ih, (hasFDerivAt_family G hm hi n x).fderiv]
    simp_rw [s]
    exact (e.symm.toLinearIsometry.integral_comp_comm _).symm

variable [TopologicalSpace A] [OpensMeasurableSpace A] [SecondCountableTopology A]

theorem integrable_clm (G : A → 𝓢(V, ℂ)) (hG : Continuous G) (hi : ∀ m, Integrable (fun a => sn m (G a)) μ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (L : 𝓢(V, ℂ) →L[ℂ] F) : Integrable (fun a => L (G a)) μ := by
  obtain ⟨C, m, -, h⟩ := exists_sn_clm L
  haveI : SecondCountableTopologyEither A F := secondCountableTopologyEither_of_left A _
  exact ((hi m).const_mul C).mono' (L.continuous.comp hG).aestronglyMeasurable (Eventually.of_forall fun a => h _)

theorem integral_jet (G : A → 𝓢(V, ℂ)) (hG : Continuous G) (f : 𝓢(V, ℂ)) (hf : ∀ x, f x = ∫ a, G a x ∂μ)
    (hi : ∀ m, Integrable (fun a => sn m (G a)) μ) (m : ℕ) : ∫ a, J m (G a) ∂μ = J m f := by
  have hm (n : ℕ) (x : V) : AEStronglyMeasurable (fun a => (iteratedFDeriv ℝ n (G a) x : MM V n)) μ := by
    have c : Continuous fun a => (iteratedFDeriv ℝ n (G a) x : MM V n) := by
      have := (ev n ⟨(0, n), Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩)⟩ x).continuous.comp
        ((J n).continuous.comp hG)
      refine this.congr fun a => ?_
      change (‖x‖ ^ 0 : ℝ) • (iteratedFDeriv ℝ n (G a) x : MM V n) = _
      rw [pow_zero, one_smul]
    haveI : SecondCountableTopologyEither A (MM V n) := secondCountableTopologyEither_of_left A _
    exact c.aestronglyMeasurable
  refine Jets.ext fun p x => ?_
  rw [← (ev m p x).integral_comp_comm (integrable_clm G hG hi (J m))]
  simp only [J_apply, ev_jet]
  rw [integral_smul, ← iteratedFDeriv_integral G f hf hm hi]

/-- The integral of a continuous family with integrable seminorms commutes with every continuous linear map. -/
theorem integral_clm (G : A → 𝓢(V, ℂ)) (hG : Continuous G) (f : 𝓢(V, ℂ)) (hf : ∀ x, f x = ∫ a, G a x ∂μ)
    (hi : ∀ m, Integrable (fun a => sn m (G a)) μ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : 𝓢(V, ℂ) →L[ℂ] F) : ∫ a, L (G a) ∂μ = L f := by
  obtain ⟨C, m, hC, hL⟩ := exists_sn_clm L
  let J₂ : 𝓢(V, ℂ) →L[ℂ] Jets V m × F := (J m).prod L
  let S : Submodule ℂ (Jets V m × F) := (LinearMap.range J₂.toLinearMap).topologicalClosure
  have hS : ∀ z ∈ S, ‖z.2‖ ≤ C * ‖z.1‖ := by
    intro z hz
    have cl : IsClosed {z : Jets V m × F | ‖z.2‖ ≤ C * ‖z.1‖} :=
      isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)
    refine closure_minimal ?_ cl hz
    rintro _ ⟨h, rfl⟩
    exact (hL h).trans (mul_le_mul_of_nonneg_left (sn_le_norm_jet m h) hC)
  have mem (h : 𝓢(V, ℂ)) : J₂ h ∈ S := Submodule.le_topologicalClosure _ ⟨h, rfl⟩
  have z := S.sub_mem (integral_mem_closed S (Submodule.isClosed_topologicalClosure _) (fun a => J₂ (G a))
    (integrable_clm G hG hi J₂) fun a => mem _) (mem f)
  have e : ∫ a, J₂ (G a) ∂μ = (J m f, ∫ a, L (G a) ∂μ) := by
    rw [← integral_jet G hG f hf hi m]; exact integral_pair (integrable_clm G hG hi (J m)) (integrable_clm G hG hi L)
  have h := hS _ z
  rw [e] at h
  have h1 : ((J m f, ∫ a, L (G a) ∂μ) - J₂ f).1 = 0 := sub_self (J m f)
  have h2 : ((J m f, ∫ a, L (G a) ∂μ) - J₂ f).2 = ∫ a, L (G a) ∂μ - L f := rfl
  rw [h1, h2, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem exists_integral (G : A → 𝓢(V, ℂ)) (hG : Continuous G) (hs : ∀ k n, Integrable (fun a => SchwartzMap.seminorm ℂ k n (G a)) μ) :
    ∃ F : 𝓢(V, ℂ), (∀ x, F x = ∫ a, G a x ∂μ) ∧ ∀ w : 𝓢(V, ℂ) →L[ℂ] ℂ, ∫ a, w (G a) ∂μ = w F := by
  have hi (m : ℕ) : Integrable (fun a => sn m (G a)) μ := by
    refine (integrable_finsetSum (Finset.Iic (m, m)) fun p _ => hs p.1 p.2).mono'
      ((continuous_sn m).comp hG).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sn_nonneg _ _)]
    exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun p hp =>
      Finset.single_le_sum (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℂ p.1 p.2 (G a)) (fun _ _ => apply_nonneg _ _) hp
  have hm (n : ℕ) (x : V) : AEStronglyMeasurable (fun a => (iteratedFDeriv ℝ n (G a) x : MM V n)) μ := by
    have c : Continuous fun a => (iteratedFDeriv ℝ n (G a) x : MM V n) := by
      refine ((ev n ⟨(0, n), Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩)⟩ x).continuous.comp
        ((J n).continuous.comp hG)).congr fun a => ?_
      change (‖x‖ ^ 0 : ℝ) • (iteratedFDeriv ℝ n (G a) x : MM V n) = _
      rw [pow_zero, one_smul]
    haveI : SecondCountableTopologyEither A (MM V n) := secondCountableTopologyEither_of_left A _
    exact c.aestronglyMeasurable
  have d := iteratedFDeriv_family G hm hi
  let F : 𝓢(V, ℂ) :=
    { toFun := fun x => ∫ a, G a x ∂μ
      smooth' := contDiff_of_differentiable_iteratedFDeriv fun n _ x => by
        rw [funext (d n)]; exact (hasFDerivAt_family G hm hi n x).differentiableAt
      decay' := fun k n => ⟨∫ a, SchwartzMap.seminorm ℂ k n (G a) ∂μ, fun x => by
        rw [d, ← norm_norm x, ← norm_pow, ← norm_smul, ← integral_smul]
        refine norm_integral_le_of_norm_le (hs k n) (Eventually.of_forall fun a => ?_)
        rw [norm_smul, norm_pow, norm_norm]
        exact SchwartzMap.le_seminorm ℂ k n (G a) x⟩ }
  exact ⟨F, fun _ => rfl, integral_clm G hG F (fun _ => rfl) hi⟩

end Integral

/-! ## Translations -/

section Translate

/-- The translated function `x ↦ g (x - a)`. -/
def tr (a : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) := SchwartzMap.compSubConstCLM ℂ a

@[simp] theorem tr_apply (a : V) (g : 𝓢(V, ℂ)) (x : V) : tr a g x = g (x - a) := rfl

theorem tr_zero (g : 𝓢(V, ℂ)) : tr 0 g = g := by ext x; simp

theorem tr_tr (a b : V) (g : 𝓢(V, ℂ)) : tr a (tr b g) = tr (a + b) g := by ext x; simp [sub_sub]

theorem iteratedFDeriv_tr (a : V) (g : 𝓢(V, ℂ)) (n : ℕ) (x : V) : iteratedFDeriv ℝ n (tr a g) x = iteratedFDeriv ℝ n g (x - a) :=
  iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := g) n a x

/-- The seminorms of a translated function grow at most like a power of the translation. -/
theorem seminorm_tr_le (g : 𝓢(V, ℂ)) (k n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, SchwartzMap.seminorm ℂ k n (tr a g) ≤ C * (1 + ‖a‖) ^ k := by
  refine ⟨2 ^ (max k n) * sn (max k n) g, mul_nonneg (by positivity) (sn_nonneg _ _), fun a => ?_⟩
  refine SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg (mul_nonneg (by positivity) (sn_nonneg _ _)) (by positivity)) fun x => ?_
  rw [iteratedFDeriv_tr]
  have h := pow_le_sn (le_max_left k n) (le_max_right k n) g (x - a)
  have hx : ‖x‖ ≤ (1 + ‖x - a‖) * (1 + ‖a‖) := by
    have := norm_le_norm_sub_add x a
    nlinarith [norm_nonneg (x - a), norm_nonneg a]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g (x - a)‖
      ≤ ((1 + ‖x - a‖) * (1 + ‖a‖)) ^ k * ‖iteratedFDeriv ℝ n g (x - a)‖ := by gcongr
    _ = (1 + ‖x - a‖) ^ k * ‖iteratedFDeriv ℝ n g (x - a)‖ * (1 + ‖a‖) ^ k := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem tendsto_tr_zero (g : 𝓢(V, ℂ)) : Tendsto (fun a : V => tr a g) (𝓝 0) (𝓝 g) := by
  refine ((schwartz_withSeminorms ℂ V ℂ).tendsto_nhds _ _).mpr ?_
  rintro ⟨k, n⟩ ε hε
  set C := 2 ^ (k + n + 1) * sn (k + n + 1) g with hC
  have C0 : 0 ≤ C := mul_nonneg (by positivity) (sn_nonneg _ _)
  have ht : Tendsto (fun a : V => C * ‖a‖) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [ht.eventually_lt_const hε, Metric.closedBall_mem_nhds (0 : V) one_pos] with a ha h1
  replace h1 : ‖a‖ ≤ 1 := by simpa using h1
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_) ha
  have e : iteratedFDeriv ℝ n (tr a g - g : 𝓢(V, ℂ)) x = iteratedFDeriv ℝ n g (x - a) - iteratedFDeriv ℝ n g x := by
    rw [← iteratedFDeriv_tr]
    exact iteratedFDeriv_sub_apply ((tr a g).smooth n).contDiffAt (g.smooth n).contDiffAt
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n g) :=
    (g.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n)
  have hb : ∀ y ∈ Metric.closedBall x 1, ‖fderiv ℝ ((‖x‖ ^ k) • iteratedFDeriv ℝ n g) y‖ ≤ C := by
    intro y hy
    have hxy : ‖y - x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hx : ‖x‖ ≤ 1 + ‖y‖ := by linarith [norm_le_norm_add_norm_sub y x]
    rw [fderiv_const_smul (hd y)]
    calc _ ≤ ‖(‖x‖ ^ k : ℝ)‖ * ‖fderiv ℝ (iteratedFDeriv ℝ n g) y‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) g y‖ := by rw [Real.norm_of_nonneg (by positivity), norm_fderiv_iteratedFDeriv]
      _ ≤ (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) g y‖ := by gcongr
      _ ≤ C := pow_le_sn (by omega) (by omega) g y
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hd y).const_smul (‖x‖ ^ k)) hb (convex_closedBall x 1)
    (Metric.mem_closedBall_self zero_le_one) (show x - a ∈ Metric.closedBall x 1 by simp [Metric.mem_closedBall, h1])
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  rw [e]; simpa using h

/-- A translated function depends continuously on the translation. -/
theorem continuous_translate (g : 𝓢(V, ℂ)) : Continuous fun a : V => tr a g := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have h : Tendsto (fun b : V => b - a) (𝓝 a) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have := (tendsto_tr_zero (tr a g)).comp h
  simpa [ContinuousAt, Function.comp_def, tr_tr] using this

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [TopologicalSpace A] [OpensMeasurableSpace A] [SecondCountableTopology A]

/-- A superposition of translated functions is a Schwartz function, and continuous functionals commute with it. -/
theorem exists_superposition (u : A → ℂ) (v : A → V) (hu : Continuous u) (hv : Continuous v)
    (hi : ∀ k : ℕ, Integrable (fun a => ‖u a‖ * (1 + ‖v a‖) ^ k) μ) (g : 𝓢(V, ℂ)) :
    ∃ F : 𝓢(V, ℂ), (∀ x, F x = ∫ a, u a * g (x - v a) ∂μ) ∧ ∀ w : 𝓢(V, ℂ) →L[ℂ] ℂ, ∫ a, u a * w (tr (v a) g) ∂μ = w F := by
  have hG : Continuous fun a => u a • tr (v a) g := hu.smul ((continuous_translate g).comp hv)
  obtain ⟨F, h1, h2⟩ := exists_integral (μ := μ) (fun a => u a • tr (v a) g) hG fun k n => by
    obtain ⟨C, C0, hC⟩ := seminorm_tr_le g k n
    refine ((hi k).const_mul C).mono'
      ((((schwartz_withSeminorms ℂ V ℂ).continuous_seminorm (k, n)).comp hG).aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _), map_smul_eq_mul]
    calc ‖u a‖ * SchwartzMap.seminorm ℂ k n (tr (v a) g) ≤ ‖u a‖ * (C * (1 + ‖v a‖) ^ k) := by gcongr; exact hC _
      _ = _ := by ring
  exact ⟨F, h1, fun w => by simpa using h2 w⟩

end Translate

end
end TargetReconstruction.Scaling
