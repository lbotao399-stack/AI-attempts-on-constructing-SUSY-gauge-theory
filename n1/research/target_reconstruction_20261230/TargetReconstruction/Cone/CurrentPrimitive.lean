import TargetReconstruction.Cone.CurrentField

/-! Integrals at separated times, the local error and the time cutoff. -/

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {η : ℝ → ℝ} {F : FieldFn} {b w e : Profile} {t T : ℝ}

def whole (F : FieldFn) (f : ℝ → ℝ) (w : Profile) (p : Pt) :=
  f p.1 • w p.2 • F p.1 p.2

theorem safe {f : ℝ → ℝ} (h : Off F) (hf : Bump f) (hw : Bump w)
    (hz : (∀ᶠ s in 𝓝 (0:ℝ), f s = 0) ∨ (∀ᶠ x in 𝓝 (0:E), w x = 0)) :
    Integrable (whole F f w) (volume.prod volume) := by
  have c : Continuous (whole F f w) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases he : p.1 ≠ 0 ∨ p.2 ≠ 0
    · exact (hf.1.continuous.comp continuous_fst).continuousAt.smul
        ((hw.1.continuous.comp continuous_snd).continuousAt.smul (h p he))
    push Not at he
    refine (continuousAt_const (y := (0:ℂ))).congr ?_
    rcases hz with hz | hz
    · rw [← he.1] at hz
      filter_upwards [(continuous_fst.continuousAt (x := p)).eventually hz] with q hq
      simp [whole,hq,he.1]
    rw [← he.2] at hz
    filter_upwards [(continuous_snd.continuousAt (x := p)).eventually hz] with q hq
    simp [whole,hq]
  apply c.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (hf.2.isCompact.prod hw.2.isCompact) ?_
  intro p hp
  exact ⟨subset_tsupport _ (show f p.1 ≠ 0 from fun e => hp (by simp [whole,e])),
    subset_tsupport _ (show w p.2 ≠ 0 from fun e => hp (by simp [whole,e]))⟩

theorem whole_eq {f : ℝ → ℝ} (hi : Integrable (whole F f w) (volume.prod volume)) :
    (∫ p : Pt, whole F f w p) = ∫ s, f s • slice F w s := by
  rw [Measure.volume_eq_prod,integral_prod _ hi]
  simp only [whole, slice, integral_smul]

def rt (η : ℝ → ℝ) (t T s : ℝ) := rho η t (s-T)

theorem rt_bump (hη : TimeBump η) (ht : 0 < t) (T : ℝ) : Bump (rt η t T) :=
  ⟨(rho_bump hη ht).1.comp (by fun_prop),
    (rho_bump hη ht).2.comp_homeomorph (Homeomorph.subRight T)⟩

theorem rt_zero (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ |T|) :
    ∀ᶠ s in 𝓝 (0:ℝ), rt η t T s = 0 := by
  filter_upwards [ball_mem_nhds (0:ℝ) (half_pos ht)] with s hs
  have hs' : |s| < t/2 := mem_ball_zero_iff.mp hs
  by_contra hn
  have ha := abs_sub_le T s 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ha
  linarith [rho_small hη ht hn]

theorem whole_int (h : Off F) (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ |T|) (hw : Bump w) :
    Integrable (whole F (rt η t T) w) (volume.prod volume) :=
  safe h (rt_bump hη ht T) hw (.inl (rt_zero hη ht hT))

theorem avg_eq (h : Off F) (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ |T|) (hw : Bump w) :
    avg (rho η t) (slice F w) T = ∫ p : Pt, whole F (rt η t T) w p :=
  (whole_eq (whole_int h hη ht hT hw)).symm

theorem both (hT : t ≤ T) : t ≤ |T| ∧ t ≤ |-T| :=
  ⟨hT.trans (le_abs_self T),by rw [abs_neg]; exact hT.trans (le_abs_self T)⟩

theorem lin1 (a b c d e : ℝ) (z : ℂ) :
    a • (b + c * d + e) • z = a • b • z + c • a • d • z + a • e • z := by
  simp; ring

theorem lin2 (a b c d e : ℝ) (x y z X Y Z n : ℂ) :
    (x + c • y + z) - (X + c • Y + Z) - ((a+c*b+d)*e) • n =
      (x-X-(a*e) • n) + c • (y-Y-(b*e) • n) + (z-Z-(d*e) • n) := by
  simp; ring

theorem avg_lin (h : Off F) (hη : TimeBump η) (ht : 0 < t) (a : ℝ) (ha : t ≤ |a|)
    {w u : Profile} (he : Bump e) (hw : Bump w) (hu : Bump u) (c : ℝ) :
    avg (rho η t) (slice F (e + c • w + u)) a =
      avg (rho η t) (slice F e) a + c • avg (rho η t) (slice F w) a + avg (rho η t) (slice F u) a := by
  have hw' : Bump (fun x => c * w x) := ⟨contDiff_const.mul hw.1, hw.2.mul_left⟩
  have hb : Bump (e + c • w + u) := ⟨(he.1.add hw'.1).add hu.1,(he.2.add hw'.2).add hu.2⟩
  have eq := fun {w} (hw : Bump w) => avg_eq h hη ht ha hw
  have hi := fun {w} (hw : Bump w) => whole_int h hη ht ha hw
  have ii : Integrable (fun p => c • whole F (rt η t a) w p) (volume.prod volume) := (hi hw).smul c
  have ij : Integrable (fun p => whole F (rt η t a) e p + c • whole F (rt η t a) w p) (volume.prod volume) := (hi he).add ii
  rw [eq hb,eq he,eq hw,eq hu,← integral_smul, Measure.volume_eq_prod,
    ← integral_add (hi he) ii, ← integral_add ij (hi hu)]
  exact integral_congr_ae (Eventually.of_forall fun p => lin1 (rt η t a p.1) (e p.2) c (w p.2) (u p.2) (F p.1 p.2))

/-- Linearity for separated plates, including the subtracted mass. -/
theorem linear (h : Off F) (hη : TimeBump η) (n : ℂ) : Linear F n η := by
  intro t T ht hT e w u he hw hu c
  unfold Scores residual diff
  rw [avg_lin h hη ht _ (both hT).1 he hw hu c,avg_lin h hη ht _ (both hT).2 he hw hu c]
  exact lin2 (e 0) (w 0) c (u 0) _ _ _ _ _ _ _ _

theorem trans_bump (hw : Bump w) (a : E) : Bump (tr a w) :=
  ⟨hw.1.comp (by fun_prop), hw.2.comp_homeomorph (Homeomorph.subRight a)⟩

theorem avg_cv (h : Off F) (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ |T|)
    (hw : Bump w) (he : Bump e) :
    Integrable (fun a => e a • avg (rho η t) (slice F (tr a w)) T) ∧
    avg (rho η t) (slice F (cv e w)) T =
      ∫ a, e a • avg (rho η t) (slice F (tr a w)) T := by
  let f := rt η t T
  let g := fun (p : Pt) (a : E) => e a • whole F f (tr a w) p
  have hf := rt_bump hη ht T
  have hc : Continuous (uncurry g) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.1.1 = 0
    · have hz := rt_zero hη ht hT
      rw [← hp] at hz
      refine (continuousAt_const (y := (0:ℂ))).congr ?_
      filter_upwards [((continuous_fst.comp continuous_fst).continuousAt (x := p)).eventually hz] with q hq
      change rt η t T q.1.1 = p.1.1 at hq
      simp [uncurry,g,whole,f,hq,hp]
    have hg : ContinuousAt (fun q : Pt × E => F q.1.1 q.1.2) p :=
      (h p.1 (.inl hp)).comp (f := Prod.fst) continuous_fst.continuousAt
    exact (he.1.continuous.comp continuous_snd).continuousAt.smul
      ((hf.1.continuous.comp (continuous_fst.comp continuous_fst)).continuousAt.smul
        ((hw.1.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).continuousAt.smul hg))
  have hi : Integrable (uncurry g) (volume.prod volume) := by
    apply hc.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf.2.isCompact.prod (hw.2.isCompact.add he.2.isCompact)).prod he.2.isCompact) ?_
    intro p hp
    have ha : e p.2 ≠ 0 := fun z => hp (by simp [uncurry,g,z])
    have hb : w (p.1.2-p.2) ≠ 0 := fun z => hp (by simp [uncurry,g,whole,tr,z])
    have hs : f p.1.1 ≠ 0 := fun z => hp (by simp [uncurry,g,whole,z])
    exact ⟨⟨subset_tsupport _ hs, ⟨_,subset_tsupport _ hb,_,subset_tsupport _ ha,sub_add_cancel _ _⟩⟩,
      subset_tsupport _ ha⟩
  have eq (a : E) : e a • avg (rho η t) (slice F (tr a w)) T = ∫ p, g p a := by
    rw [avg_eq h hη ht hT (trans_bump hw a), ← integral_smul]
  simp_rw [eq]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [avg_eq h hη ht hT (bump_cv he hw), ← integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [g, whole, tr, cv, convolution_mul]
  rw [← integral_smul_const, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun a => by simp [f]; ring)

/-- Fubini keeps the spatial smearing intact when applying the power bound. -/
theorem error (h : Off F) (hη : TimeBump η) (hb : Bump b) (n : ℂ) (p : LocalBound F η b) :
    Error F n η b := by
  obtain ⟨K,C,hC⟩ := p
  obtain ⟨M,hM⟩ := (bump_auto hb).2.exists_bound_of_continuous (bump_auto hb).1.continuous
  let A := |M| * (∫ s, η s)^2 * ‖n‖
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨K, |C| + A, by positivity, fun t T ht ht' hT e he => ?_⟩
  obtain ⟨i₁,e₁⟩ := avg_cv h hη ht (both hT).1 (bump_auto hb) he
  obtain ⟨i₂,e₂⟩ := avg_cv h hη ht (both hT).2 (bump_auto hb) he
  have hd : ‖diff (rho η t) (slice F (cv e (auto b))) T‖ ≤ |C| / t^K * size e := by
    rw [diff, e₁,e₂,← integral_sub i₁ i₂]
    simp_rw [← smul_sub]
    exact norm_int_smul he fun a _ => (hC t T ht ht' hT a).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have h0 : ‖cv e (auto b) 0‖ ≤ |M| * size e := by
    unfold size
    rw [cv,convolution_mul,← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integ he).norm.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM _).trans (le_abs_self M)) (norm_nonneg _)
  have se := size_nn e
  unfold Scores residual
  refine (norm_sub_le _ _).trans ?_
  rw [rho_mass hη ht,norm_smul,norm_mul,Real.norm_eq_abs ((∫ s, η s)^2), abs_of_nonneg (sq_nonneg _)]
  refine (add_le_add hd (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h0 (sq_nonneg _)) (norm_nonneg _))).trans ?_
  have le : A * size e ≤ A * size e / t^K := le_div_self (by positivity) (by positivity)
    (pow_le_one₀ ht.le ht')
  unfold A at *
  simp only [div_eq_mul_inv] at le ⊢
  linarith only [le]

end
end TargetReconstruction.Cone.Current

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {η : ℝ → ℝ} {t T : ℝ}

def prim {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ → X) (s : ℝ) :=
  ∫ x in (0:ℝ)..s, q x

theorem prim_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {q : ℝ → X} (h : Continuous q) (s : ℝ) : HasDerivAt (prim q) (q s) s :=
  (h.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem prim_cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {q : ℝ → X} (h : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (prim q) := by
  rw [contDiff_infty_iff_deriv, show deriv (prim q) = q from funext fun s =>
    (prim_deriv h.continuous s).deriv]
  exact ⟨fun s => (prim_deriv h.continuous s).differentiableAt,h⟩

def window (η : ℝ → ℝ) (t T s : ℝ) := prim (rho η t) (s+T) - prim (rho η t) (s-T)

theorem window_deriv (h : TimeBump η) (ht : 0 < t) (T s : ℝ) :
    HasDerivAt (window η t T) (rt η t (-T) s - rt η t T s) s := by
  have he := prim_deriv (rho_bump h ht).1.continuous
  unfold window
  simpa only [comp_def,rt,sub_neg_eq_add,mul_one] using
    ((he (s+T)).comp s ((hasDerivAt_id' s).add_const T)).fun_sub
      ((he (s-T)).comp (h := fun y => y-T) s ((hasDerivAt_id' s).sub_const T))

theorem window_eq (h : TimeBump η) (ht : 0 < t) (T s : ℝ) :
    window η t T s = ∫ x in s-T..s+T, rho η t x :=
  intervalIntegral.integral_interval_sub_left
    ((rho_bump h ht).1.continuous.intervalIntegrable _ _)
    ((rho_bump h ht).1.continuous.intervalIntegrable _ _)

theorem window_bump (h : TimeBump η) (ht : 0 < t) (hT : t ≤ T) :
    Bump (window η t T) := by
  have hc := prim_cd (rho_bump h ht).1
  refine ⟨(hc.comp (by fun_prop : ContDiff ℝ ∞ fun s => s+T)).sub
    (hc.comp (by fun_prop : ContDiff ℝ ∞ fun s => s-T)), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(T+t)) (b := T+t)) ?_
  intro s hs
  by_contra he
  apply hs
  rw [window_eq h ht]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le (by linarith : s-T ≤ s+T)] at hx
  by_contra hn
  have hx' := abs_lt.mp (rho_small h ht hn)
  exact he ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem window_near (h : TimeBump η) (ht : 0 < t) (hT : t ≤ T) :
    ∀ᶠ s in 𝓝 (0:ℝ), window η t T s = ∫ x, rho η t x := by
  filter_upwards [ball_mem_nhds (0:ℝ) (half_pos ht)] with s hs
  have hs' := abs_lt.mp (show |s| < t/2 from mem_ball_zero_iff.mp hs)
  rw [window_eq h ht]
  refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
  have hx' := abs_lt.mp (rho_small h ht hx)
  exact ⟨by linarith,by linarith⟩

theorem window_parts (h : TimeBump η) (ht : 0 < t) (hT : t ≤ T)
    {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) :
    (∫ s, window η t T s • q s) = diff (rho η t) (prim q) T := by
  have hw := window_bump h ht hT
  have hp := prim_cd hq
  have hi {f : ℝ → ℝ} (hf : Bump f) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
      Integrable (fun s => f s • g s) :=
    (hf.1.continuous.smul hg.continuous).integrable_of_hasCompactSupport hf.2.smul_right
  have h1 := hi (rt_bump h ht (-T)) hp
  have h2 := hi (rt_bump h ht T) hp
  have ew (s : ℝ) : fderiv ℝ (window η t T) s 1 = rt η t (-T) s - rt η t T s :=
    (window_deriv h ht T s).deriv
  have ep (s : ℝ) : fderiv ℝ (prim q) s 1 = q s := (prim_deriv hq.continuous s).deriv
  have ib := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := window η t T) (g := prim q) (v := (1:ℝ)) (μ := volume)
    (by simp_rw [ew, sub_smul]; exact h1.sub h2)
    (by simp_rw [ep]; exact hi hw hq) (hi hw hp)
    (fun s _ => hw.1.differentiable (by simp) s) (fun s _ => hp.differentiable (by simp) s)
  simp_rw [ew, ep, sub_smul] at ib
  rw [integral_sub h1 h2, neg_sub] at ib
  exact ib

end
end TargetReconstruction.Cone.Current
