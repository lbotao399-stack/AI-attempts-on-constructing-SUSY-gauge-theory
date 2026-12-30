import SchwartzKernel.Local

/-! # A functional that vanishes on derivatives does not change under translations -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open MeasureTheory Filter Metric

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The function moved by `y`. -/
def tr (f : 𝓢(V, ℂ)) (y : V) : 𝓢(V, ℂ) := atom f (y, 0)

theorem tr_apply (f : 𝓢(V, ℂ)) (y x : V) : tr f y x = f (x - y) := by
  simp [tr, atom_apply, wave]

theorem tr_coe (f : 𝓢(V, ℂ)) (y : V) : (tr f y : V → ℂ) = fun x => f (x - y) := funext (tr_apply f y)

theorem tsupport_tr {f : 𝓢(V, ℂ)} {p y : V} {r s : ℝ} (hf : tsupport f ⊆ closedBall p r) (hy : ‖y‖ ≤ s) :
    tsupport (tr f y) ⊆ closedBall p (r + s) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [Function.mem_support, tr_apply] at hx
  have := hf (subset_tsupport _ hx)
  rw [mem_closedBall, dist_eq_norm] at this ⊢
  calc ‖x - p‖ = ‖(x - y - p) + y‖ := by congr 1; abel
    _ ≤ ‖x - y - p‖ + ‖y‖ := norm_add_le _ _
    _ ≤ r + s := add_le_add this hy

theorem tsupport_pderiv (f : 𝓢(V, ℂ)) (v : V) : tsupport (SchwartzMap.pderivCLM ℂ v f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  rw [Function.mem_support, SchwartzMap.pderivCLM_apply] at hx
  by_contra h
  exact hx (by rw [fderiv_of_not_mem_tsupport ℝ h]; rfl)

theorem pderiv_tr (f : 𝓢(V, ℂ)) (v y : V) : SchwartzMap.pderivCLM ℂ v (tr f y) = tr (SchwartzMap.pderivCLM ℂ v f) y := by
  ext x
  rw [tr_apply, SchwartzMap.pderivCLM_apply, SchwartzMap.pderivCLM_apply, tr_coe, fderiv_comp_sub]

theorem tr_ftc (f : 𝓢(V, ℂ)) (x y : V) :
    f x - f (x - y) = ∫ t in Set.Icc (0 : ℝ) 1, SchwartzMap.pderivCLM ℂ y f (x - t • y) := by
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => f (x - t • y)) (-(SchwartzMap.pderivCLM ℂ y f (x - t • y))) t := by
    have h1 : HasDerivAt (fun t : ℝ => x - t • y) (-y) t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_sub x
    have h2 := (((f.smooth 1).differentiable le_rfl) (x - t • y)).hasFDerivAt.comp_hasDerivAt t h1
    rwa [map_neg, ← SchwartzMap.pderivCLM_apply ℂ y f] at h2
  have c : Continuous fun t : ℝ => -(SchwartzMap.pderivCLM ℂ y f (x - t • y)) :=
    ((SchwartzMap.pderivCLM ℂ y f).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).neg
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, one_smul, zero_smul, sub_zero] at i
  linear_combination i

/-- The unit interval as a parameter on the line. -/
def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp_mem (t : ℝ) : clamp t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem clamp_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp t = t := by simp [clamp, ht.1, ht.2]
theorem continuous_clamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)

/-- The path of translated functions. -/
def path (D : 𝓢(V, ℂ)) (y : V) (t : ℝ) : 𝓢(V, ℂ) := tr D (clamp t • y)

theorem small_path {y : V} {s : ℝ} (hy : ‖y‖ ≤ s) (t : ℝ) : ‖clamp t • y‖ ≤ s := by
  rw [norm_smul, Real.norm_of_nonneg (clamp_mem t).1]
  exact (mul_le_of_le_one_left (norm_nonneg y) (clamp_mem t).2).trans hy

variable [FiniteDimensional ℝ V]

theorem continuous_tr (f : 𝓢(V, ℂ)) (hf : HasCompactSupport f) : Continuous (tr f) :=
  (continuous_atom f hf).comp (continuous_id.prodMk continuous_const)

theorem compact_of_ball {f : 𝓢(V, ℂ)} {p : V} {r : ℝ} (hf : tsupport f ⊆ closedBall p r) : HasCompactSupport f := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  exact (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport _) hf

theorem continuous_path (D : 𝓢(V, ℂ)) (hD : HasCompactSupport D) (y : V) : Continuous (path D y) :=
  (continuous_tr D hD).comp (continuous_clamp.smul continuous_const)

/-- A functional that vanishes on derivatives does not change under a translation. -/
theorem Loc.shift {p : V} {r s : ℝ} {ℓ : 𝓢(V, ℂ) → ℂ} (h : Loc (closedBall p (r + s)) ℓ)
    (hd : ∀ v (f : 𝓢(V, ℂ)), tsupport f ⊆ closedBall p (r + s) → ℓ (SchwartzMap.pderivCLM ℂ v f) = 0) {f : 𝓢(V, ℂ)}
    (hf : tsupport f ⊆ closedBall p r) {y : V} (hy : ‖y‖ ≤ s) : ℓ (tr f y) = ℓ f := by
  have s0 : 0 ≤ s := (norm_nonneg y).trans hy
  have hf' : tsupport f ⊆ closedBall p (r + s) := hf.trans (closedBall_subset_closedBall (by linarith))
  have hy' := tsupport_tr hf hy
  have hDs := (tsupport_pderiv f y).trans hf
  have hG := continuous_path _ (compact_of_ball hDs) y
  have hdiff : tsupport (f - tr f y) ⊆ closedBall p (r + s) := (suppIn _ isClosed_closedBall).sub_mem (x := f) (y := tr f y) hf' hy'
  have ftc (x : V) : (f - tr f y) x = ∫ t in Set.Icc (0 : ℝ) 1, path (SchwartzMap.pderivCLM ℂ y f) y t x := by
    rw [SchwartzMap.sub_apply, tr_apply, tr_ftc]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [path, clamp_eq ht, tr_apply]
  have key := h.integral isClosed_closedBall _ hG (fun t => tsupport_tr hDs (small_path hy t)) (f - tr f y) hdiff
    (μ := volume.restrict (Set.Icc 0 1)) ftc fun m => ((continuous_sn m).comp hG).continuousOn.integrableOn_Icc
  have z (t : ℝ) : ℓ (path (SchwartzMap.pderivCLM ℂ y f) y t) = 0 := by
    rw [path, ← pderiv_tr]; exact hd y _ (tsupport_tr hf (small_path hy t))
  simp only [z, integral_zero] at key
  have l := h.lin (-1) (tr f y) f hy' hf'
  have e : (-1 : ℂ) • tr f y + f = f - tr f y := by
    ext x; simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, SchwartzMap.sub_apply, smul_eq_mul]; ring
  rw [e, ← key] at l
  linear_combination l

end SchwartzKernel
