import Recon.Stmt.Tube
import SchwartzKernel.Integral

/-! # The integral of a family of Schwartz functions

`familyIntegral : FamilyIntegral`. The integral is smooth and decays (`hasFDerivAt_family`, `iteratedFDeriv_family`), so it is a Schwartz function.
Then `SchwartzKernel.integral_clm` applies. The differentiation is that of `SchwartzKernel.iteratedFDeriv_integral`, without its assumption that the
integral is a Schwartz function. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open MeasureTheory Filter GoT SchwartzKernel

namespace Recon.Family

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type*} [MeasurableSpace A] {μ : Measure A}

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
    (bound := fun a => sn (n + 1) (G a)) one_pos (Eventually.of_forall fun x => hm n x) (integrable_jet G hm hi n x)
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

theorem exists_integral (G : A → 𝓢(V, ℂ)) (hG : Continuous G) (hs : ∀ k n, Integrable (fun a => SchwartzMap.seminorm ℂ k n (G a)) μ) :
    ∃ F : 𝓢(V, ℂ), (∀ x, F x = ∫ a, G a x ∂μ) ∧ ∀ w : 𝓢(V, ℂ) →L[ℂ] ℂ, ∫ a, w (G a) ∂μ = w F := by
  have hi (m : ℕ) : Integrable (fun a => sn m (G a)) μ := by
    refine (integrable_finset_sum (Finset.Iic (m, m)) fun p _ => hs p.1 p.2).mono'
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

end Recon.Family

namespace Recon

theorem familyIntegral : FamilyIntegral := fun _ G hG hs => Family.exists_integral G hG hs

example : FamilyIntegral := familyIntegral

end Recon
