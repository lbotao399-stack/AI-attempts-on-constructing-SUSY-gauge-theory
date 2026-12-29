import XuGap.Sprint01OriginalBalance

/-!
# Differentiation of actual finite source integrals by finite rank

On the span of the mass slices the integral is a continuous linear
map for pointwise convergence. The argument only requires integrability
of each slice. It uses the same link measure throughout.
-/
noncomputable section
namespace XuGap.Sprint01.MassSpan
open MeasureTheory Filter Topology Finset

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℝ → Ω → ℂ}

omit [MeasurableSpace Ω] in
theorem spanFinite (h : MassSpan F) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range F)) := by
  obtain ⟨ι, hi, c, f, ef⟩ := h
  let S := Submodule.span ℂ (Set.range f)
  letI : FiniteDimensional ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range f)
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  have e : F m = ∑ j, c m j • f j := by
    funext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ef]
  rw [e]
  exact S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)

theorem inSpan (hi : ∀ m, Integrable (F m) μ) (p : Ω → ℂ)
    (hp : p ∈ Submodule.span ℂ (Set.range F)) : Integrable p μ := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,rfl⟩ := hx
    exact hi m
  | zero => exact integrable_zero _ _ _
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

theorem differentiate {Y : Ω → ℂ} (h : MassSpan F)
    (hi : ∀ m, Integrable (F m) μ) (d : ∀ u, HasDerivAt (fun m => F m u) (Y u) 0) :
    Integrable Y μ ∧ HasDerivAt (fun m => ∫ u, F m u ∂μ) (∫ u, Y u ∂μ) 0 := by
  let K := Submodule.span ℂ (Set.range F)
  letI : FiniteDimensional ℂ K := h.spanFinite
  have mem (m : ℝ) : F m ∈ K := Submodule.subset_span ⟨m,rfl⟩
  let q (m : ℝ) : K := ⟨((m⁻¹:ℝ):ℂ) • (F m - F 0), K.smul_mem _ (K.sub_mem (mem m) (mem 0))⟩
  have lim : Tendsto (fun m => (q m : Ω → ℂ)) (𝓝[≠] (0:ℝ)) (𝓝 Y) := by
    apply tendsto_pi_nhds.mpr
    intro u
    simpa only [q, zero_add, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (d u))
  have hY : Y ∈ K := K.closed_of_finiteDimensional.mem_of_tendsto lim
    (Eventually.of_forall fun m => (q m).property)
  let G : K →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∫ u, (p : Ω → ℂ) u ∂μ
      map_add' := fun p r => integral_add (inSpan hi _ p.property) (inSpan hi _ r.property)
      map_smul' := fun c p => integral_smul c (p : Ω → ℂ) }
  have l : Tendsto q (𝓝[≠] (0:ℝ)) (𝓝 (⟨Y,hY⟩ : K)) := tendsto_subtype_rng.mpr lim
  have t := (G.continuous_of_finiteDimensional.tendsto _).comp l
  refine ⟨inSpan hi _ hY, hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  have eq (m : ℝ) : (G ∘ q) m =
      m⁻¹ • ((∫ u, F (0+m) u ∂μ) - ∫ u, F 0 u ∂μ) := by
    change (∫ u, ((m⁻¹:ℝ):ℂ) • (F m u - F 0 u) ∂μ) = _
    rw [integral_smul, integral_sub (hi m) (hi 0), zero_add, smul_eq_mul, Complex.real_smul]
  exact t.congr' (Eventually.of_forall eq)

end XuGap.Sprint01.MassSpan
end

#print axioms XuGap.Sprint01.MassSpan.spanFinite
#print axioms XuGap.Sprint01.MassSpan.inSpan
#print axioms XuGap.Sprint01.MassSpan.differentiate
