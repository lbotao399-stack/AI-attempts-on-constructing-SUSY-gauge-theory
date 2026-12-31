import TargetReconstruction.Cone.CurrentPlan

/-! The time average and uniform bounds on the derivatives of distant fields. -/

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {η : ℝ → ℝ} {t T : ℝ}

theorem prof_bump (h : TimeBump η) (ht : 0 < t) : Bump (profile η t) := by
  have e : profile η t = fun s => t⁻¹ * η (t⁻¹ • s) := by
    ext s; simp [profile, div_eq_inv_mul]
  rw [e]
  exact ⟨contDiff_const.mul (h.1.1.comp (by fun_prop)),
    (h.1.2.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero ht.ne'))).mul_left⟩

theorem prof_small (h : TimeBump η) (ht : 0 < t) {s : ℝ} (hs : profile η t s ≠ 0) :
    |s| < t/4 := by
  have he := h.2 (s/t) (subset_tsupport _ (right_ne_zero_of_mul hs))
  rw [abs_div, abs_of_pos ht, div_lt_iff₀ ht] at he
  linarith

theorem rho_bump (h : TimeBump η) (ht : 0 < t) : Bump (rho η t) :=
  bump_cv (prof_bump h ht) (prof_bump h ht)

theorem rho_small (h : TimeBump η) (ht : 0 < t) {s : ℝ} (hs : rho η t s ≠ 0) :
    |s| < t/2 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := support_convolution_subset (f := profile η t) (g := profile η t)
    (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (show s ∈ support (rho η t) from hs)
  linarith [abs_add_le x y, prof_small h ht hx, prof_small h ht hy]

theorem rho_mass (h : TimeBump η) (ht : 0 < t) : (∫ s, rho η t s) = (∫ s, η s)^2 := by
  have hm : (∫ x, profile η t x) = ∫ s, η s := by
    simp only [profile, div_eq_inv_mul, integral_const_mul]
    have e := Measure.integral_comp_inv_smul_of_nonneg volume η ht.le
    simp only [smul_eq_mul, Module.finrank_self, pow_one] at e
    rw [e, inv_mul_cancel_left₀ ht.ne']
  rw [rho, cv, integral_convolution _ (integ (prof_bump h ht)) (integ (prof_bump h ht)), hm, sq]
  rfl

theorem rho_size (h : TimeBump η) (ht : 0 < t) : size (rho η t) ≤ size η ^ 2 := by
  have hm : size (profile η t) = size η := by
    have e := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖η x‖) ht.le
    simp only [smul_eq_mul, Module.finrank_self, pow_one] at e
    unfold size
    simp only [profile, div_eq_inv_mul, norm_mul, Real.norm_eq_abs (t⁻¹),
      abs_of_pos (inv_pos.mpr ht), integral_const_mul]
    rw [e, inv_mul_cancel_left₀ ht.ne']
  simpa only [rho, hm, sq] using cv_size (prof_bump h ht) (prof_bump h ht)

theorem avg_deriv {ρ : ℝ → ℝ} (h : Bump ρ) {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (avg ρ q) ∧
    ∀ n, iteratedDeriv n (avg ρ q) = fun t => ∫ x, ρ x • iteratedDeriv n q (t+x) := by
  let G := fun n t x => ρ x • iteratedDeriv n q (t+x)
  have e : avg ρ q = fun t => ∫ x, G 0 t x := by
    funext t
    unfold avg
    rw [← integral_add_left_eq_self _ t]
    simp [G]
  rw [e]
  refine tower G _ h.2.isCompact (fun n => ?_) (fun n t x hx => ?_) (fun n t x => ?_)
  · exact (h.1.continuous.comp continuous_snd).smul
      ((hq.continuous_iteratedDeriv _ (order n)).comp (continuous_fst.add continuous_snd))
  · simp [G, image_eq_zero_of_notMem_tsupport hx]
  · have d := (hq.differentiable_iteratedDeriv n (lt_of_lt_of_le
      (Nat.cast_lt.mpr n.lt_succ_self) (order (n+1))) (t+x)).hasDerivAt
    simpa only [G, iteratedDeriv_succ, one_smul, comp_def] using (d.scomp t ((hasDerivAt_id' t).add_const x)).fun_const_smul (ρ x)

/-- Translation of the time bump costs no powers of its width. -/
theorem average (h : TimeBump η) : Average η := by
  intro k
  refine ⟨2 * size η ^ 2, by positivity, fun t ht ht' q hq => ?_⟩
  obtain ⟨hc,he⟩ := avg_deriv (rho_bump h ht) hq
  have hn : ContDiff ℝ ∞ (fun s => avg (rho η t) q (-s)) := hc.comp contDiff_neg
  refine ⟨hc.sub hn, fun s => by simp [diff], fun B hb s hs => ?_⟩
  have hB := (norm_nonneg _).trans (hb 0 (by simp))
  have aux (a : ℝ) (ha : |a| ≤ 1) : ‖iteratedDeriv k (avg (rho η t) q) a‖ ≤ B * size η ^ 2 := by
    rw [he]
    refine (norm_int_smul (F := fun x => iteratedDeriv k q (a+x)) (rho_bump h ht)
      (C := B) (fun x hx => hb _ ?_)).trans (mul_le_mul_of_nonneg_left (rho_size h ht) hB)
    linarith [abs_add_le a x, rho_small h ht hx]
  unfold diff
  rw [iteratedDeriv_fun_sub (hc.contDiffAt.of_le (order k)) (hn.contDiffAt.of_le (order k)),
    iteratedDeriv_comp_neg]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  linarith [aux s hs, aux (-s) (by simpa using hs)]

end
end TargetReconstruction.Cone.Current

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}
    {η : ℝ → ℝ} {b φ : Profile} {v u : V} {t T : ℝ}

def spatial (p : Space) : E := fun i => p i.castSucc

@[simp] theorem time_pt (s : ℝ) (x : E) : pt s x 3 = s := by simp [pt]

@[simp] theorem space_pt (s : ℝ) (x : E) : spatial (pt s x) = x := by
  funext i
  change ((Fin.last 3).insertNth s x : Fin 4 → ℝ) i.castSucc = _
  rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]

theorem ext_sp {p q : Space} (hs : p 3 = q 3) (hx : spatial p = spatial q) : p = q := by
  ext i
  exact Fin.lastCases hs (fun i => congrFun hx i) i

@[simp] theorem pt_space (p : Space) : pt (p 3) (spatial p) = p :=
  ext_sp (time_pt ..) (space_pt ..)

@[fun_prop] theorem pt_cont : Continuous (uncurry pt) :=
  (PiLp.continuous_toLp _ _).comp (Continuous.finInsertNth 3 continuous_fst continuous_snd)

@[fun_prop] theorem spatial_cd : ContDiff ℝ ∞ spatial := by unfold spatial; fun_prop

theorem pt_nonzero {s : ℝ} {x : E} (h : s ≠ 0 ∨ x ≠ 0) : pt s x ≠ 0 := by
  intro he
  rcases h with h|h
  · exact h ((time_pt ..).symm.trans (congrArg (fun p : Space => p 3) he))
  · exact h ((space_pt ..).symm.trans (congrArg spatial he))

theorem inj {p : Space} (h : p ≠ 0) : Injective (Fin.cons p (0 : Fin 1 → Space)) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨_,e⟩ => h e.symm, injective_of_subsingleton _⟩

def Off (F : FieldFn) := ∀ p : Pt, p.1 ≠ 0 ∨ p.2 ≠ 0 → ContinuousAt (uncurry F) p

theorem off (H : RightAngles o G) (v u : V) : Off (field G v u) := by
  intro p hp
  have c : Continuous (fun p : Pt => (Fin.cons (pt p.1 p.2) (0 : Fin 1 → Space) : Fin 2 → Space)) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases
    · simp only [Fin.cons_zero]; exact pt_cont
    · simp only [Fin.cons_succ]; exact continuous_const
  exact (Words.cont H (inj (pt_nonzero hp)) (Fin.cons v fun _ => u)).comp (f := fun p : Pt => (Fin.cons (pt p.1 p.2) (0 : Fin 1 → Space) : Fin 2 → Space)) (c.continuousAt (x := p))

theorem field_deriv (hd : Derives G d) (v u : V) (s : ℝ) {x : E} (hx : x ≠ 0) :
    HasDerivAt (fun a => field G v u a x) (field G (d 3 v) u s x) s := by
  have e := hd 3 v 2 0 (Fin.cons v fun _ => u) (Fin.cons (pt s x) (0 : Fin 1 → Space))
    (inj (pt_nonzero (.inr hx)))
  simp only [Fin.cons_zero, Fin.update_cons_zero] at e
  have eq (a : ℝ) : pt s x + a • axis 3 = pt (s+a) x := by
    apply ext_sp
    · simp [axis]
    rw [space_pt]
    funext i
    have hh : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
    simpa [spatial, axis, hh] using congrFun (space_pt s x) i
  simp_rw [eq] at e
  have ee : HasDerivAt (fun a => field G v u (s+a) x) (field G (d 3 v) u s x) (s-s) := by rw [sub_self]; exact e
  have hc := HasDerivAt.scomp s (h := fun a => a - s) ee ((hasDerivAt_id' s).sub_const s)
  simpa only [comp_def, add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, one_smul, show ∀ a : ℝ, s + (a-s) = a by intro; ring] using hc

theorem slice_smooth (H : RightAngles o G) (hd : Derives G d) (v u : V)
    {w : Profile} (hw : Bump w) (hz : ∀ᶠ x in 𝓝 (0 : E), w x = 0) :
    ContDiff ℝ ∞ (slice (field G v u) w) ∧
    ∀ n, iteratedDeriv n (slice (field G v u) w) = slice (field G ((d 3)^[n] v) u) w := by
  let g := fun n s x => w x • field G ((d 3)^[n] v) u s x
  refine tower g _ hw.2.isCompact (fun n => ?_) (fun n t x hx => ?_) (fun n s x => ?_)
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases h : p.2 = 0
    · have hh : ∀ᶠ q in 𝓝 p, w q.2 = 0 :=
        (show Tendsto Prod.snd (𝓝 p) (𝓝 (0:E)) by rw [← h]; exact continuous_snd.continuousAt).eventually hz
      refine (continuousAt_const (y := (0:ℂ))).congr ?_
      filter_upwards [hh] with q hq
      simp [g,hq,uncurry]
    exact (hw.1.continuous.comp continuous_snd).continuousAt.smul (off H _ _ _ (.inr h))
  · simp [g, image_eq_zero_of_notMem_tsupport hx]
  · by_cases h : x = 0
    · subst x
      simp [g, hz.self_of_nhds]
      exact hasDerivAt_const _ _
    simpa only [g, iterate_succ_apply'] using
      (field_deriv hd ((d 3)^[n] v) u s h).fun_const_smul (w x)

theorem field_bound (H : RightAngles o G) (hf : FarBounded G) (v u : V) :
    ∃ C : ℝ, ∀ p : Space, 1 ≤ ‖p‖ →
      ‖G 2 (Fin.cons p (0 : Fin 1 → Space)) (Fin.cons v fun _ => u)‖ ≤ C := by
  let z := (0 : Fin 1 → Space)
  obtain ⟨C,r,h⟩ := hf 1 1 (fun _ => v) (fun _ => u) {z} {z} isCompact_singleton
    isCompact_singleton (fun _ _ => injective_of_subsingleton _) (fun _ _ => injective_of_subsingleton _)
  have hc : ContinuousOn (fun p => G 2 (Fin.cons p z) (Fin.cons v fun _ => u))
      (Metric.closedBall 0 r ∩ {p : Space | 1 ≤ ‖p‖}) := by
    refine fun p hp => ContinuousAt.continuousWithinAt ?_
    have ne : p ≠ 0 := by have := hp.2; intro e; norm_num [e] at this
    have c : Continuous (fun p : Space => (Fin.cons p z : Fin 2 → Space)) := by
      apply continuous_pi
      intro i
      cases i using Fin.cases <;> simp [z] <;> fun_prop
    exact (Words.cont H (inj ne) (Fin.cons v fun _ => u)).comp (f := fun p : Space => (Fin.cons p z : Fin 2 → Space)) (c.continuousAt (x := p))
  obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)).exists_bound_of_continuousOn hc
  refine ⟨max B C, fun p hp => ?_⟩
  rcases le_total ‖p‖ r with hpr|hpr
  · exact le_max_of_le_left (hB p ⟨mem_closedBall_zero_iff.mpr hpr,hp⟩)
  have he := h z rfl z rfl (-p) (by rwa [norm_neg])
  have ht := H.translation 2 (-p) _ (Fin.cons v fun _ => u) (inj (p := p) (by
    intro e; norm_num [e] at hp))
  rw [← ht]
  refine le_max_of_le_right (le_of_eq_of_le ?_ he)
  congr 2
  · congr 1; funext i; fin_cases i
    · change p + -p = 0; simp
    · rfl
  · funext i; fin_cases i <;> rfl

/-- The translated field labels give the bounds for all time derivatives. -/
theorem tail (H : RightAngles o G) (hd : Derives G d) (hf : FarBounded G) (v u : V) :
    Tail (field G v u) := by
  intro k
  obtain ⟨C,hC⟩ := field_bound H hf ((d 3)^[k] v) u
  refine ⟨C, fun w hw hfar => ?_⟩
  have hz : ∀ᶠ x in 𝓝 (0 : E), w x = 0 := by
    filter_upwards [ball_mem_nhds (0 : E) zero_lt_one] with x hx
    exact hfar x (mem_ball_zero_iff.mp hx)
  obtain ⟨hc,he⟩ := slice_smooth H hd v u hw hz
  refine ⟨hc, fun s _ => ?_⟩
  rw [he]
  refine norm_int_smul hw fun x hx => hC (pt s x) ?_
  have hn : 1 ≤ ‖x‖ := le_of_not_gt (fun lt => hx (hfar x lt))
  refine hn.trans ?_
  conv_lhs => rw [← space_pt s x]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    PiLp.norm_apply_le (pt s x) i.castSucc

end
end TargetReconstruction.Cone.Current
