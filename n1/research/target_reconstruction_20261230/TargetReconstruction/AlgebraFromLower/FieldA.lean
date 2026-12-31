import TargetReconstruction.AlgebraFromLower.Nodes
import TargetReconstruction.FluxInputs.Compose

/-! The box argument of FluxInputs.Bump requires only smoothness away from coincidences. -/
namespace TargetReconstruction.LowerAlgebra.A_Field
open Complex MeasureTheory Filter Paper Flux.Bump
open scoped Topology ContDiff ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {W : Word V → ℂ} {d : Fin 4 → V →ₗ[ℂ] V} {D : V →ₗ[ℂ] V}
    {J : Fin 4 → V} {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i : Fin k}
    {f : Space → ℝ}

/-- Varying the inserted point preserves smoothness away from the other points. -/
theorem smoothInsert (E : Smooth W G) (hx : Function.Injective x)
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
theorem zeroDiv (E : Smooth W G) (hc : Flux.Conserved G J) (hx : Function.Injective x)
    {p : Space} (hp : p ∉ Set.range x) : div (field G J x u) p = 0 := by
  have h := hc (k+1) 0 (Fin.cons (J 0) u) (Fin.cons p x)
    (Fin.cons_injective_iff.mpr ⟨hp, hx⟩)
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  have hz := congrArg (fun z : ℂ => -I * z) h
  simp only [Finset.mul_sum, mul_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) hz
  have hd := (smoothInsert (J := J) (u := u) E hx hp μ).differentiableAt (by simp)
  unfold field
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul,
    ← hd.lineDeriv_eq_fderiv, ← mul_assoc]
  have hw : Flux.Bump.weight μ = -I * (if μ = 3 then I else 1) := by
    by_cases hm : μ = 3 <;> simp [Flux.Bump.weight, hm]
  rw [hw]
  rfl

/-- Every sufficiently small box has flux equal to the negative integral of the density. -/
theorem box_eq (E : Smooth W G) (hc : Flux.Conserved G J) (hx : Function.Injective x)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (h₁ : ∀ᶠ p in 𝓝 (x i), f p = 1)
    (h₀ : ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), boxFlux G J (x i) s x u =
      -∑ μ, Flux.Bump.weight μ * ∫ p, (fderiv ℝ f p (EuclideanSpace.single μ 1) : ℂ) *
        corr G J x u μ p := by
  have hu (μ : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
      ContDiffAt ℝ ∞ (field G J x u μ) p :=
    contDiffAt_const.mul (smoothInsert E hx hp μ)
  have hz (j : Fin k) : ∃ a : ℝ, ∀ᶠ p in 𝓝 (x j), f p = a := by
    by_cases hj : j = i
    · subst j
      exact ⟨1, h₁⟩
    exact ⟨0, h₀ j hj⟩
  have hi : Integrable (density f (field G J x u)) :=
    integrable_finsetSum _ fun μ _ => integrable_term hf hs hz hu μ
  filter_upwards [self_mem_nhdsWithin, small_cube h₁] with s hs' hbox
  have hr : 0 < s := hs'
  obtain ⟨g, hg, hgs, hgz, he, he'⟩ := excise hr hf hs h₀
  rw [← integral_density hf hs hz hu]
  symm
  refine (exterior (F := fun μ => g • field G J x u μ)
    (fun μ => smooth_mul (hu μ) hg hgz) (fun _ => hgs.smul_right)
    (x i) hr hi ?_ ?_).trans (surface hr ?_)
  · intro y hy
    simp [density, (zero_near (hbox y hy)).eq_of_nhds]
  · intro y hy
    rw [div_mul hg hgz hu (fun _ hp => zeroDiv E hc hx hp)]
    simp only [density, (he' y hy).fderiv_eq]
  · intro y hy hd
    exact (he _ hd).trans (hbox y hy).self_of_nhds

theorem bump (E : Smooth W G) (hd : Cone.Derives G d) (hc : Carrier o G d J D) :
    Flux.Bump o G J D := by
  intro k u x hx i f hf hs h₁ h₀
  have h : Flux.Conserved G J := Flux.conserved_of hd hc.conserved
  exact tendsto_nhds_unique tendsto_const_nhds
    ((hc.flux k u x hx i).congr' (box_eq E h hx hf hs h₁ h₀))

/-- The real part gives the same derivative when the test is real. -/
theorem der_real {χ : Test} (hr : ∀ x, conj (χ x) = χ x) (μ : Fin 4) (p : Space) :
    Words.der μ χ p =
      (fderiv ℝ (re ∘ χ) p (EuclideanSpace.single μ 1) : ℂ) := by
  have eq : ⇑χ = ofRealCLM ∘ (re ∘ χ) := by
    exact funext fun x => (Complex.conj_eq_iff_re.mp (hr x)).symm
  have hs : ContDiff ℝ ∞ (re ∘ χ) := reCLM.contDiff.comp (χ.smooth ⊤)
  have he := (ofRealCLM.hasFDerivAt.comp p
    (hs.differentiable (by simp) p).hasFDerivAt).fderiv
  rw [Words.der, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [← eq] at he
  rw [he]
  rfl

end
end TargetReconstruction.LowerAlgebra.A_Field
