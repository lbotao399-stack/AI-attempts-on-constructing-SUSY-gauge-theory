import SchwartzKernel.Jets

/-! # Integrals of families of Schwartz functions

`integral_clm`: if `f x = ∫ G a x` for a continuous family `G` with integrable seminorms, then `L f = ∫ L (G a)` for each continuous
linear map `L` into a Banach space. The Schwartz space need not be known to be complete. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology BoundedContinuousFunction

open MeasureTheory Filter

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Integrals of families -/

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
      (bound := fun a => sn (n + 1) (G a)) univ_mem (Eventually.of_forall fun x => hm n x) (int n x)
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

end Integral

end SchwartzKernel
