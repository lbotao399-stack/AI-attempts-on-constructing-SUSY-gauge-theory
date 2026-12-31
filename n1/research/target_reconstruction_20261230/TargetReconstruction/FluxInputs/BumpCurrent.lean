import TargetReconstruction.FluxInputs.BumpBox

namespace TargetReconstruction.Flux.Bump
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {J : Fin 4 → V} {k : ℕ} {x : Fin k → Space} {u : Fin k → V}

/-- Insert the current at the first position. -/
def corr (G : Points V) (J : Fin 4 → V) (x : Fin k → Space) (u : Fin k → V)
    (μ : Fin 4) (p : Space) : ℂ :=
  G (k+1) (Fin.cons p x) (Fin.cons (J μ) u)

/-- Multiply the conservation weights by the common factor `-I`. -/
def weight (μ : Fin 4) : ℂ := if μ = 3 then 1 else -I

/-- The weighted current has ordinary divergence zero away from the fields. -/
def field (G : Points V) (J : Fin 4 → V) (x : Fin k → Space) (u : Fin k → V)
    (μ : Fin 4) (p : Space) : ℂ :=
  weight μ * corr G J x u μ p

/-- Varying the inserted point preserves smoothness away from the other points. -/
theorem smooth_corr (E : Euclidean o G) (hx : Function.Injective x)
    {p : Space} (hp : p ∉ Set.range x) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (corr G J x u μ) p := by
  have h : ContDiff ℝ ∞ (fun q : Space => (Fin.cons q x : Fin (k+1) → Space)) := by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact contDiff_id
    | succ j => simp only [Fin.cons_succ]; exact contDiff_const
  have hs : ContDiffOn ℝ ∞ (corr G J x u μ) (Set.range x)ᶜ :=
    (E.smooth (k+1) (Fin.cons (J μ) u)).comp h.contDiffOn
      (fun _ hq => Fin.cons_injective_iff.mpr ⟨hq, hx⟩)
  exact hs.contDiffAt ((Set.finite_range x).isClosed.isOpen_compl.mem_nhds hp)

/-- The conservation equation in the first slot gives the desired weighted sum. -/
theorem conserved_div (E : Euclidean o G) (hc : Conserved G J) (hx : Function.Injective x)
    {p : Space} (hp : p ∉ Set.range x) : div (field G J x u) p = 0 := by
  have h := hc (k+1) 0 (Fin.cons (J 0) u) (Fin.cons p x)
    (Fin.cons_injective_iff.mpr ⟨hp, hx⟩)
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  have hz := congrArg (fun z : ℂ => -I * z) h
  simp only [Finset.mul_sum, mul_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) hz
  have hd := (smooth_corr (J := J) (u := u) E hx hp μ).differentiableAt (by simp)
  unfold field
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul,
    ← hd.lineDeriv_eq_fderiv, ← mul_assoc]
  have hw : weight μ = -I * (if μ = 3 then I else 1) := by
    by_cases hm : μ = 3 <;> simp [weight, hm]
  rw [hw]
  rfl

variable {U : Fin 4 → Space → ℂ} {f : Space → ℝ}

/-- A smooth multiplier vanishing near each field removes all singularities. -/
theorem smooth_mul {g : Space → ℂ}
    (hg : ∀ p ∉ Set.range x, ContDiffAt ℝ ∞ g p)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ j, f =ᶠ[𝓝 (x j)] 0) :
    ContDiff ℝ ∞ (f • g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ Set.range x
  · obtain ⟨j, rfl⟩ := hp
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hz j] with q hq
    simp [hq]
  exact hf.contDiffAt.smul (hg p hp)

/-- A locally constant function has zero derivative throughout a neighborhood. -/
theorem zero_near {p : Space} {a : ℝ} (h : ∀ᶠ q in 𝓝 p, f q = a) :
    fderiv ℝ f =ᶠ[𝓝 p] 0 := by
  have he : f =ᶠ[𝓝 p] (fun _ => a) := h
  filter_upwards [he.fderiv (𝕜 := ℝ)] with q hq
  simp [hq]

/-- The density pairs the gradient of the test function with the current. -/
def density (f : Space → ℝ) (U : Fin 4 → Space → ℂ) (p : Space) : ℂ :=
  ∑ μ, fderiv ℝ f p (EuclideanSpace.single μ 1) • U μ p

/-- Each term of the density is smooth and compactly supported. -/
theorem integrable_term (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hz : ∀ j, ∃ a : ℝ, ∀ᶠ p in 𝓝 (x j), f p = a)
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p) (μ : Fin 4) :
    Integrable (fun p => fderiv ℝ f p (EuclideanSpace.single μ 1) • U μ p) := by
  let v : Space := EuclideanSpace.single μ 1
  have h : ContDiff ℝ ∞ (fun p => fderiv ℝ f p v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have he (j : Fin k) : (fun p => fderiv ℝ f p v) =ᶠ[𝓝 (x j)] 0 := by
    obtain ⟨a, ha⟩ := hz j
    filter_upwards [zero_near ha] with q hq
    simp [hq]
  exact (smooth_mul (hu μ) h he).continuous.integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ v).smul_right

/-- Conservation reduces the divergence of a product to the derivative of the cutoff. -/
theorem div_mul (hf : ContDiff ℝ ∞ f) (hz : ∀ j, f =ᶠ[𝓝 (x j)] 0)
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p)
    (hd : ∀ p ∉ Set.range x, div U p = 0) (p : Space) :
    div (fun μ => f • U μ) p = density f U p := by
  by_cases hp : p ∈ Set.range x
  · obtain ⟨j, rfl⟩ := hp
    refine Finset.sum_congr rfl fun μ _ => ?_
    have he : f • U μ =ᶠ[𝓝 (x j)] (fun _ => (0 : ℂ)) := by
      filter_upwards [hz j] with q hq
      simp [hq]
    have h0 : f =ᶠ[𝓝 (x j)] (fun _ => (0 : ℝ)) := hz j
    simp [he.fderiv_eq, h0.fderiv_eq]
  calc
    _ = f p • div U p + density f U p := by
      unfold div density
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [fderiv_smul (hf.differentiable (by simp) p)
        ((hu μ p hp).differentiableAt (by simp))]
      rfl
    _ = _ := by rw [hd p hp, smul_zero, zero_add]

/-- The integral of the density expands into the four weighted integrals. -/
theorem integral_density (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hz : ∀ j, ∃ a : ℝ, ∀ᶠ p in 𝓝 (x j), f p = a)
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (field G J x u μ) p) :
    (∫ p, density f (field G J x u) p) =
      ∑ μ, weight μ * ∫ p, (fderiv ℝ f p (EuclideanSpace.single μ 1) : ℂ) *
        corr G J x u μ p := by
  unfold density
  rw [integral_finsetSum _ fun μ _ => integrable_term hf hs hz hu μ]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    dsimp only
    rw [Complex.real_smul, field, mul_left_comm])

end
end TargetReconstruction.Flux.Bump
