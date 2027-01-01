import TargetReconstruction.Cone.CurrentPair

/-! The flux identity for a plateau and the smooth side integral. -/

namespace TargetReconstruction.Cone.Current.Box
open Complex MeasureTheory Filter Paper TargetReconstruction.Flux.Bump
open scoped Topology ContDiff
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {J : Fin 4 → V} {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i : Fin k}
    {r : ℝ} {f g : Space → ℝ} {D : V →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V}

/-- The null conservation label imposes the weighted divergence identity. -/
theorem conserved (hd : Derives G d) (h : Flows o G d J D) : Flux.Conserved G J := by
  intro k i u x hx
  have e := h.conserved k i u x hx
  rw [MultilinearMap.map_update_sum] at e
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) e
  rw [(hd μ (J μ) k i u x hx).deriv, MultilinearMap.map_update_smul, smul_eq_mul]

-- Adapted from FluxInputs.BumpCurrent and FluxInputs.Bump using smoothness and
-- conservation alone. The multiplier may take any constant value at the insertion.
theorem smooth_corr (E : RightAngles o G) (hx : Function.Injective x)
    {p : Space} (hp : p ∉ Set.range x) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (Flux.Bump.corr G J x u μ) p := by
  have h : ContDiff ℝ ∞ (fun q : Space => (Fin.cons q x : Fin (k+1) → Space)) := by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact contDiff_id
    | succ j => simp only [Fin.cons_succ]; exact contDiff_const
  have hs : ContDiffOn ℝ ∞ (Flux.Bump.corr G J x u μ) (Set.range x)ᶜ :=
    (E.smooth (k+1) (Fin.cons (J μ) u)).comp h.contDiffOn
      (fun _ hq => Fin.cons_injective_iff.mpr ⟨hq, hx⟩)
  exact hs.contDiffAt ((Set.finite_range x).isClosed.isOpen_compl.mem_nhds hp)

/-- The conservation equation in the first slot gives the desired weighted sum. -/
theorem conserved_div (E : RightAngles o G) (hc : Flux.Conserved G J) (hx : Function.Injective x)
    {p : Space} (hp : p ∉ Set.range x) : div (Flux.Bump.field G J x u) p = 0 := by
  have h := hc (k+1) 0 (Fin.cons (J 0) u) (Fin.cons p x)
    (Fin.cons_injective_iff.mpr ⟨hp, hx⟩)
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  have hz := congrArg (fun z : ℂ => -I * z) h
  simp only [Finset.mul_sum, mul_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) hz
  have hd := (smooth_corr (J := J) (u := u) E hx hp μ).differentiableAt (by simp)
  unfold Flux.Bump.field
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul,
    ← hd.lineDeriv_eq_fderiv, ← mul_assoc]
  have hw : weight μ = -I * (if μ = 3 then I else 1) := by
    by_cases hm : μ = 3 <;> simp [weight, hm]
  rw [hw]
  rfl

theorem small_cube_const {c : Space} {a : ℝ} (h : ∀ᶠ p in 𝓝 c, f p = a) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y ∈ cube 4 s, ∀ᶠ p in 𝓝 (point c y), f p = a := by
  have hp : Continuous (point c) := continuous_const.add
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous
  have ht : Tendsto (point c) (𝓝 0) (𝓝 c) := by
    simpa [point] using hp.continuousAt (x := 0) |>.tendsto
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (ht.eventually h.eventually_nhds)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with s hs hse
  intro y hy
  apply he
  rw [dist_zero_right]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 < s from hs).le).mpr
    fun i => by rw [Real.norm_eq_abs]; exact mem_cube.mp hy i) hse

theorem surface {a : ℝ} (hr : 0 < r) (h : ∀ y ∈ cube 4 r, r ≤ dist (point (x i) y) (x i) →
      g (point (x i) y) = a) :
    (∑ μ : Fin 4, ∫ z in cube 3 r,
      ((g • Flux.Bump.field G J x u μ) (point (x i) (μ.insertNth r z)) -
       (g • Flux.Bump.field G J x u μ) (point (x i) (μ.insertNth (-r) z)))) =
      a • boxFlux G J (x i) r x u := by
  unfold boxFlux
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← integral_const_mul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  have he (b : ℝ) (ha : |b| = r) :
      g (point (x i) (μ.insertNth b z)) = a := by
    obtain ⟨hm, hd⟩ := face (x i) μ hz ha
    exact h _ hm hd
  have hmul (p : Space) : (g • Flux.Bump.field G J x u μ) p = g p • Flux.Bump.field G J x u μ p := rfl
  simp only [hmul, he r (abs_of_pos hr), he (-r) (by rw [abs_neg, abs_of_pos hr]),
    smul_sub, mul_sub]
  rfl

/-- Every sufficiently small box has flux equal to the negative integral of the density. -/
theorem flux_eq {a : ℝ} (E : RightAngles o G) (hc : Flux.Conserved G J) (hx : Function.Injective x)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (h₁ : ∀ᶠ p in 𝓝 (x i), f p = a)
    (h₀ : ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), a • boxFlux G J (x i) s x u =
      -∑ μ, weight μ * ∫ p, (fderiv ℝ f p (EuclideanSpace.single μ 1) : ℂ) *
        Flux.Bump.corr G J x u μ p := by
  have hu (μ : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
      ContDiffAt ℝ ∞ (Flux.Bump.field G J x u μ) p :=
    contDiffAt_const.mul (smooth_corr E hx hp μ)
  have hz (j : Fin k) : ∃ a : ℝ, ∀ᶠ p in 𝓝 (x j), f p = a := by
    by_cases hj : j = i
    · subst j
      exact ⟨a, h₁⟩
    exact ⟨0, h₀ j hj⟩
  have hi : Integrable (density f (Flux.Bump.field G J x u)) :=
    integrable_finsetSum _ fun μ _ => integrable_term hf hs hz hu μ
  filter_upwards [self_mem_nhdsWithin, small_cube_const h₁] with s hs' hbox
  have hr : 0 < s := hs'
  obtain ⟨g, hg, hgs, hgz, he, he'⟩ := excise hr hf hs h₀
  rw [← integral_density hf hs hz hu]
  symm
  refine (exterior (F := fun μ => g • Flux.Bump.field G J x u μ)
    (fun μ => smooth_mul (hu μ) hg hgz) (fun _ => hgs.smul_right)
    (x i) hr hi ?_ ?_).trans (surface hr ?_)
  · intro y hy
    simp [density, (zero_near (hbox y hy)).eq_of_nhds]
  · intro y hy
    rw [div_mul hg hgz hu (fun _ hp => conserved_div E hc hx hp)]
    simp only [density, (he' y hy).fderiv_eq]
  · intro y hy hd
    exact (he _ hd).trans (hbox y hy).self_of_nhds

/-- A smooth cutoff evaluates the flux, scaled by its value at the origin. -/
theorem identity (H : RightAngles o G) (hd : Derives G d) (h : Flows o G d J D) (v : V)
    (hf : Bump f) {a : ℝ} (he : ∀ᶠ p in 𝓝 (0 : Space), f p = a) :
    -(∑ μ, weight μ * ∫ p, fderiv ℝ f p (axis μ) •
      G 2 (Fin.cons p (0 : Fin 1 → Space)) (Fin.cons (J μ) fun _ => v)) =
      a • G 1 0 (fun _ => D v) := by
  have lim := h.flux 1 (fun _ => v) 0 (Function.injective_of_subsingleton _) 0
  have hh : (fun n : Fin 1 => if n < 0 then o.par v else if n = 0 then D v else v) = fun _ => D v := by
    funext i; fin_cases i; simp
  rw [hh] at lim
  have eq := flux_eq (u := fun _ : Fin 1 => v) (x := 0) (i := 0) H (conserved hd h)
    (Function.injective_of_subsingleton _) hf.1 hf.2 he (fun j hj => (hj (Subsingleton.elim _ _)).elim)
  simp only [Complex.real_smul]
  exact tendsto_nhds_unique tendsto_const_nhds ((lim.const_smul a).congr' eq)

end
end TargetReconstruction.Cone.Current.Box

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}
    {η : ℝ → ℝ} {b φ : Profile} {v u : V} {t T : ℝ}
open TargetReconstruction.Flux.Bump (weight)

def spaceL : Space →L[ℝ] E :=
  ContinuousLinearMap.pi (fun i : Fin 3 => EuclideanSpace.proj i.castSucc)

theorem slab_d {f : ℝ → ℝ} (hf : Bump f) (hb : Bump b) (p y : Space) :
    fderiv ℝ (slab f b) p y =
      f (p 3) * fderiv ℝ b (spatial p) (spatial y) +
      b (spatial p) * fderiv ℝ f (p 3) (y 3) := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj 3
  have e : slab f b = (f ∘ L) * (b ∘ spaceL) := rfl
  have ha := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp p L.hasFDerivAt)
  have hc := ((hb.1.differentiable (by simp) _).hasFDerivAt.comp p spaceL.hasFDerivAt)
  rw [e,(ha.mul hc).fderiv]
  rfl

def gradB (b : Profile) (i : Fin 3) (x : E) := fderiv ℝ b x (spatial (axis i.castSucc))

theorem grad_bump (hb : Bump b) (i : Fin 3) : Bump (gradB b i) :=
  ⟨(hb.1.fderiv_right (by simp)).clm_apply contDiff_const, hb.2.fderiv_apply ℝ _⟩

theorem grad_zero (hf : Flat b) (i : Fin 3) : ∀ᶠ x in 𝓝 (0:E), gradB b i x = 0 := by
  have e : b =ᶠ[𝓝 (0:E)] (fun _ => b 0) := hf
  filter_upwards [e.fderiv (𝕜 := ℝ)] with x hx
  simp [gradB,hx]

def side (G : Points V) (J : Fin 4 → V) (u : V) (b : Profile) (i : Fin 3) :=
  slice (field G (J i.castSucc) u) (gradB b i)

theorem side_cd (H : RightAngles o G) (hd : Derives G d) (hb : Bump b) (hf : Flat b)
    (J : Fin 4 → V) (u : V) (i : Fin 3) : ContDiff ℝ ∞ (side G J u b i) :=
  (slice_smooth H hd _ _ (grad_bump hb i) (grad_zero hf i)).1

def total (G : Points V) (J : Fin 4 → V) (u : V) (b : Profile) (s : ℝ) :=
  ∑ i : Fin 3, weight i.castSucc * side G J u b i s

theorem side_integral (H : RightAngles o G) (hb : Bump b) (hf : Flat b) (J : Fin 4 → V)
    (u : V) {f : ℝ → ℝ} (h : Bump f) (i : Fin 3) :
    (∫ p, fderiv ℝ (slab f b) p (axis i.castSucc) • two G (J i.castSucc) u p 0)
      = ∫ s, f s • side G J u b i s := by
  rw [integral_pt,side, ← whole_eq (safe (off H (J i.castSucc) u) h (grad_bump hb i) (.inr (grad_zero hf i)))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hz : axis i.castSucc 3 = 0 := by
    have he : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last _
    simp [axis,Ne.symm he]
  dsimp only
  rw [slab_d h hb,time_pt,space_pt,hz,map_zero,mul_zero,add_zero,mul_smul,two_pt]
  rfl

theorem time_integral (H : RightAngles o G) (hb : Bump b) (v u : V)
    (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ T) :
    (∫ p, fderiv ℝ (slab (window η t T) b) p (axis 3) • two G v u p 0) =
      -diff (rho η t) (slice (field G v u) b) T := by
  have h := off H v u
  have i₁ : Integrable (whole (field G v u) (rt η t T) b) := whole_int h hη ht (both hT).1 hb
  have i₂ : Integrable (whole (field G v u) (rt η t (-T)) b) := whole_int h hη ht (both hT).2 hb
  rw [integral_pt,diff,neg_sub,avg_eq h hη ht (both hT).1 hb, avg_eq h hη ht (both hT).2 hb,
    ← integral_sub i₂ i₁]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hz : spatial (axis 3) = 0 := by
    funext i
    have he : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last _
    simp [spatial,axis,he]
  have ed : fderiv ℝ (window η t T) p.1 1 = _ := (window_deriv hη ht T p.1).deriv
  dsimp only
  rw [slab_d (window_bump hη ht hT) hb,time_pt,space_pt,hz,map_zero,mul_zero,zero_add,
    show axis 3 3 = 1 by simp [axis],ed,two_pt,mul_comm,mul_smul,sub_smul]
  rfl

theorem box_apply (H : RightAngles o G) (hd : Derives G d) (h : Flows o G d J D)
    (u : V) (hb : Bump b) (hf : Flat b) (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ T) :
    -(∑ μ, weight μ * ∫ p, fderiv ℝ (slab (window η t T) b) p (axis μ) • two G (J μ) u p 0) =
      (b 0 * ∫ s, rho η t s) • G 1 0 (fun _ => D u) := by
  have he : ∀ᶠ p in 𝓝 (0:Space), slab (window η t T) b p = b 0 * ∫ s, rho η t s := by
    have h1 : Tendsto (fun p : Space => p 3) (𝓝 0) (𝓝 0) :=
      (show Continuous fun p : Space => p 3 by fun_prop).continuousAt
    have h2 : Tendsto spatial (𝓝 0) (𝓝 0) := spatial_cd.continuous.continuousAt
    filter_upwards [h1.eventually (window_near hη ht hT), h2.eventually hf] with p hp hp'
    rw [slab,hp,hp',mul_comm]
  refine Eq.trans ?_ (Box.identity H hd h u (slab_bump (window_bump hη ht hT) hb) he)
  congr 1
  refine Finset.sum_congr rfl fun μ _ => congrArg (weight μ * ·)
    (integral_congr_ae (Eventually.of_forall fun p => ?_))
  have e := two_pt G (J μ) u (p 3) (spatial p)
  rw [field,pt_space] at e
  dsimp only
  rw [e]

theorem side_sum (H : RightAngles o G) (hd : Derives G d) (J : Fin 4 → V) (u : V)
    (hb : Bump b) (hf : Flat b) {f : ℝ → ℝ} (h : Bump f) :
    (∑ i : Fin 3, weight i.castSucc *
      ∫ p, fderiv ℝ (slab f b) p (axis i.castSucc) • two G (J i.castSucc) u p 0) =
      ∫ s, f s • total G J u b s := by
  have hi (i : Fin 3) : Integrable (fun s => f s • (weight i.castSucc * side G J u b i s)) :=
    (h.1.continuous.smul (continuous_const.mul (side_cd H hd hb hf J u i).continuous)).integrable_of_hasCompactSupport
      h.2.smul_right
  simp only [total,Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [side_integral H hb hf J u h,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun s => by simp [mul_left_comm])

/-- Conservation reduces the contribution of a plateau to a smooth side integral. -/
theorem jump (H : RightAngles o G) (hd : Derives G d) (h : Flows o G d J D) (hη : TimeBump η) :
    Jump (FJ o G J) (valJ o G J D) η := by
  intro w hw hf
  let u := o.star (J 3)
  have hc : ContDiff ℝ ∞ (total G J u w) :=
    ContDiff.sum (fun i _ => contDiff_const.mul (side_cd H hd hw hf J u i))
  refine ⟨prim (total G J u w), prim_cd hc, fun t T ht hT => ?_⟩
  have e := box_apply H hd h u hw hf hη ht hT
  rw [Fin.sum_univ_castSucc, side_sum H hd J u hw hf (window_bump hη ht hT),
    window_parts hη ht hT hc, show Fin.last 3 = (3:Fin 4) from rfl, time_integral H hw _ _ hη ht hT,
    show weight 3 = 1 by simp [weight],one_mul] at e
  unfold Scores residual FJ valJ
  rw [← e]
  abel

end
end TargetReconstruction.Cone.Current
