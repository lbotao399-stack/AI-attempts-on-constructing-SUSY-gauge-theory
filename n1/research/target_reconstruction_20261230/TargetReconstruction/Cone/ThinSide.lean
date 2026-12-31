import TargetReconstruction.Cone.ThinPlan
import TargetReconstruction.Cone.CurrentSpace
import TargetReconstruction.Cone.CurrentPrimitive

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function Metric
open Flux.Jump (sp mk db)
open Current (size cv dil)
open scoped Topology ContDiff Convolution
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k R : ℕ} {x : Config k} {K : Set (Config k)}

theorem plateau {a : E} (hR : 2 ≤ (R:ℝ)) (ha : ‖a‖ ≤ 3*(R:ℝ)/2) : cover R a = 1 := by
  unfold cover wide
  conv_rhs => rw [← (Mass.inner.integral_normed (μ := volume)),← integral_sub_left_eq_self core volume a]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h : core (a-y) = 0
  · simp [h]
  have hd : a-y ∈ support (Mass.inner.normed volume) := h
  rw [ContDiffBump.support_normed_eq,mem_ball_zero_iff] at hd
  change ‖a-y‖ < 1 at hd
  dsimp only
  rw [Mass.outer.one_of_mem_closedBall, mul_one]
  have hr : 0 < (R:ℝ) := by linarith
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
  change ‖y‖ ≤ (R:ℝ)*2
  have h' := norm_sub_le a (a-y)
  rw [sub_sub_cancel] at h'
  linarith

theorem flat {a : E} (hR : 2 ≤ (R:ℝ)) (ha : ‖a‖ < 3*(R:ℝ)/2) :
    ∀ᶠ y in 𝓝 a, cover R y = 1 :=
  (continuous_norm.continuousAt.eventually_lt continuousAt_const ha).mono fun _ h => plateau hR h.le

theorem outside (hR : 2 ≤ (R:ℝ)) {μ : Fin 4} {a : E} (ha : a ∈ tsupport (db (cover R) μ)) :
    3*(R:ℝ)/2 ≤ ‖a‖ := by
  by_contra! h
  have he : ∀ᶠ y in 𝓝 a, db (cover R) μ y = 0 := by
    have e : cover R =ᶠ[𝓝 a] (fun _ => 1) := flat hR h
    filter_upwards [e.fderiv (𝕜 := ℝ)] with y hy
    simp [db,hy]
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) ha


theorem bump_db {w : E → ℝ} (hw : Bump w) (μ : Fin 4) : Bump (db w μ) :=
  ⟨(hw.1.fderiv_right (by simp)).clm_apply contDiff_const,Flux.Jump.db_compact hw.2 μ⟩

theorem db_size (hR : 1 ≤ R) (μ : Fin 4) :
    size (db (cover R) μ) ≤ (size Mass.outer * size (db core μ)) * R^3 := by
  let f := dil R Mass.outer
  have hf : Bump f := Current.dil_bump outerBump (by exact_mod_cast (show 0 < R from hR))
  have eq : cover R = cv f core := by
    ext a
    rw [cover,wide,cv,convolution_mul]
    simp_rw [f,dil,mul_comm (core _)]
  have e : db (cover R) μ = cv f (db core μ) := by
    rw [eq]
    funext a
    let L := ContinuousLinearMap.mul ℝ ℝ
    have h := coreBump.2.hasFDerivAt_convolution_right L (Current.integ hf).locallyIntegrable
      (coreBump.1.of_le (by simp)) a
    have hi := (coreBump.2.fderiv ℝ).convolutionExists_right (L.precompR E)
      (Current.integ hf).locallyIntegrable (coreBump.1.continuous_fderiv (by simp)) a
    rw [db,cv,h.fderiv,convolution,ContinuousLinearMap.integral_apply hi,cv,convolution_mul]
    rfl
  have d : size f = (R:ℝ)^3 * size Mass.outer := by
    simpa only [show Module.finrank ℝ E = 3 by simp [E],smul_eq_mul] using!
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x : E => ‖Mass.outer x‖) (Nat.cast_nonneg (α := ℝ) R)
  rw [e]
  exact (Current.cv_size hf (bump_db coreBump μ)).trans (by rw [d]; exact le_of_eq (by ring))

theorem spatial_le (p : Space) : ‖sp p‖ ≤ ‖p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le p i.castSucc

theorem site_le (p : Site R) : ‖sp (lattice p)‖ ≤ (R:ℝ) := by
  rw [lattice,Flux.Jump.sp_mk]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (p i).isLt.le

theorem site_zero (p : Site R) : lattice p 3 = 0 := Flux.Jump.mk_time _ _
theorem inj_move (p : Site R) (hx : Injective x) : Injective (move p x) :=
  fun _ _ h => hx (add_right_cancel h)

theorem inside (hk : IsCompact K) :
    ∀ᶠ R : ℕ in atTop, ∀ p : Site R, ∀ x ∈ K, ∀ i, ‖sp (move p x i)‖ < 3*(R:ℝ)/2 := by
  obtain ⟨B,hB⟩ := hk.isBounded.subset_closedBall 0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B))] with R hr p x hx i
  have h := (spatial_le (x i)).trans ((norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp (hB hx)))
  change ‖sp (x i) + sp (lattice p)‖ < _
  linarith [site_le p,norm_add_le (sp (x i)) (sp (lattice p))]

theorem far_one (H : RightAngles o G) (hf : FarBounded G) (v : V) (u : Fin k → V)
    (hk : IsCompact K) (hi : ∀ x ∈ K, Injective x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ p : Site R, ∀ x ∈ K, ∀ q : Space,
      3*(R:ℝ)/2 ≤ ‖sp q‖ → ‖G _ (Fin.cons q (move p x)) (Fin.cons v u)‖ ≤ C := by
  let z : Config 1 := 0
  obtain ⟨C,r,h⟩ := hf 1 k (fun _ => v) u {z} K isCompact_singleton hk
    (fun _ _ => injective_of_subsingleton _) hi
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [inside hk,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*r))]
    with R hR hr p x hx q hq
  have hq' : q ∉ Set.range (move p x) := by
    rintro ⟨i,rfl⟩
    exact (hR p x hx i).not_ge hq
  have hr' : r ≤ ‖lattice p - q‖ := by
    have he : sp q = sp (lattice p) - sp (lattice p - q) := by
      change sp q = sp (lattice p) - (sp (lattice p) - sp q)
      abel
    rw [he] at hq
    linarith [norm_sub_le (sp (lattice p)) (sp (lattice p - q)),site_le p,spatial_le (lattice p - q)]
  have e := h z rfl x hx _ hr'
  rw [← H.translation _ (-q) _ _ (Fin.cons_injective_iff.mpr ⟨hq',inj_move p (hi x hx)⟩)]
  refine (le_of_eq_of_le ?_ e).trans (le_abs_self _)
  have aux (n : ℕ) (a : n = k+1) (y : Config (k+1)) (w : Fin (k+1) → V) :
      G n (y ∘ Fin.cast a) (w ∘ Fin.cast a) = G (k+1) y w := by subst n; rfl
  rw [Fin.append_left_eq_cons,Fin.append_left_eq_cons,aux]
  congr 3
  funext i
  cases i using Fin.cases <;> simp [z,move,sub_eq_add_neg,add_assoc]

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function
open Current (prim prim_cd prim_deriv profile prof_bump prof_small diff avg_deriv size norm_int_smul order)
open scoped Topology ContDiff
noncomputable section

variable {t T : ℝ}

abbrev pulseAt (t T s : ℝ) := profile pulse t (s-T)
def gate (t T s : ℝ) := prim (profile pulse t) (s+T) - prim (profile pulse t) (s-T)

theorem gate_deriv (ht : 0 < t) (T s : ℝ) :
    HasDerivAt (gate t T) (pulseAt t (-T) s - pulseAt t T s) s := by
  have he := prim_deriv (prof_bump pulseBump ht).1.continuous
  simpa only [comp_def,gate,pulseAt,sub_neg_eq_add,mul_one] using!
    ((he (s+T)).comp s ((hasDerivAt_id' s).add_const T)).sub
      ((he (s-T)).comp (h := fun y => y-T) s ((hasDerivAt_id' s).sub_const T))

theorem gate_eq (ht : 0 < t) (T s : ℝ) :
    gate t T s = ∫ x in s-T..s+T, profile pulse t x :=
  intervalIntegral.integral_interval_sub_left
    ((prof_bump pulseBump ht).1.continuous.intervalIntegrable _ _)
    ((prof_bump pulseBump ht).1.continuous.intervalIntegrable _ _)

theorem gate_bump (ht : 0 < t) (hT : t ≤ T) : Bump (gate t T) := by
  have hc := prim_cd (prof_bump pulseBump ht).1
  refine ⟨(hc.comp (by fun_prop : ContDiff ℝ ∞ fun s => s+T)).sub
    (hc.comp (by fun_prop : ContDiff ℝ ∞ fun s => s-T)), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(T+t)) (b := T+t)) ?_
  intro s hs
  by_contra he
  apply hs
  rw [gate_eq ht]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le (by linarith : s-T ≤ s+T)] at hx
  by_contra hn
  have hx' := abs_lt.mp (prof_small pulseBump ht hn)
  exact he ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem gate_one (ht : 0 < t) (hT : t ≤ T) {s : ℝ} (hs : |s| < t/4) :
    ∀ᶠ a in 𝓝 s, gate t T a = 1 := by
  have hm : (∫ x, profile pulse t x) = 1 := by
    simp only [profile, div_eq_inv_mul, integral_const_mul]
    have e := Measure.integral_comp_inv_smul_of_nonneg volume pulse ht.le
    simp only [smul_eq_mul, Module.finrank_self, pow_one] at e
    rw [e, inv_mul_cancel_left₀ ht.ne']
    exact Flux.Jump.rise_mass (by norm_num : (-1:ℝ)/8 < 1/8)
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hs] with a ha
  rw [gate_eq ht,← hm]
  refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
  have hx' := abs_lt.mp (prof_small pulseBump ht hx)
  exact ⟨by linarith [(abs_lt.mp ha).2],by linarith [(abs_lt.mp ha).1]⟩

theorem pulse_at_bump (ht : 0 < t) (T : ℝ) : Bump (pulseAt t T) :=
  ⟨(prof_bump pulseBump ht).1.comp (by fun_prop),
    (prof_bump pulseBump ht).2.comp_homeomorph (Homeomorph.subRight T)⟩

theorem parts (ht : 0 < t) (hT : t ≤ T) {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) :
    (∫ s, gate t T s • q s) = diff (profile pulse t) (prim q) T := by
  have hw := gate_bump ht hT
  have hp := prim_cd hq
  have hi {f : ℝ → ℝ} (hf : Bump f) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
      Integrable (fun s => f s • g s) :=
    (hf.1.continuous.smul hg.continuous).integrable_of_hasCompactSupport hf.2.smul_right
  have h1 := hi (pulse_at_bump ht (-T)) hp
  have h2 := hi (pulse_at_bump ht T) hp
  have ew (s : ℝ) : fderiv ℝ (gate t T) s 1 = pulseAt t (-T) s - pulseAt t T s :=
    (gate_deriv ht T s).deriv
  have ep (s : ℝ) : fderiv ℝ (prim q) s 1 = q s := (prim_deriv hq.continuous s).deriv
  have ib := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := gate t T) (g := prim q) (v := (1:ℝ)) (μ := volume)
    (by simp_rw [ew, sub_smul]; exact h1.sub h2)
    (by simp_rw [ep]; exact hi hw hq) (hi hw hp)
    (fun s _ => hw.1.differentiable (by simp) s) (fun s _ => hp.differentiable (by simp) s)
  simp_rw [ew, ep, sub_smul] at ib
  rw [integral_sub h1 h2, neg_sub] at ib
  exact ib

/-- Cancellation after averaging a primitive costs no inverse powers of the smearing width. -/
theorem cancel {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (n : ℕ) {C : ℝ}
    (hb : ∀ s, ‖iteratedDeriv n q s‖ ≤ C) (ht : 0 < t) (ht' : (1 + 4*((n+1:ℕ):ℝ))*t ≤ 1) :
    ‖Times.L t (n+1) (diff (profile pulse t) (prim q)) t‖ ≤
      ((n+1:ℕ):ℝ) * (2 * (C * size pulse) * t^(n+1)) := by
  have hC := (norm_nonneg _).trans (hb 0)
  have hs := Current.size_nn pulse
  have hm : size (profile pulse t) = size pulse := by
    have e := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖pulse x‖) ht.le
    simp only [smul_eq_mul, Module.finrank_self, pow_one] at e
    unfold size
    simp only [profile, div_eq_inv_mul, norm_mul, Real.norm_eq_abs (t⁻¹),
      abs_of_pos (inv_pos.mpr ht), integral_const_mul]
    rw [e, inv_mul_cancel_left₀ ht.ne']
  obtain ⟨hc,he⟩ := avg_deriv (prof_bump pulseBump ht) (prim_cd hq)
  let F := Current.avg (profile pulse t) (prim q)
  have hn : ContDiff ℝ ∞ (fun s => F (-s)) := hc.comp contDiff_neg
  have aux (a : ℝ) : ‖iteratedDeriv (n+1) F a‖ ≤ C * size pulse := by
    unfold F
    rw [he,← hm]
    refine norm_int_smul (F := fun x => iteratedDeriv (n+1) (prim q) (a+x)) (prof_bump pulseBump ht) ?_
    intro x _
    rw [iteratedDeriv_succ', show deriv (prim q) = q from funext fun y => (prim_deriv hq.continuous y).deriv]
    exact hb _
  have h : ∀ s, |s| ≤ 1 → ‖iteratedDeriv (n+1) (diff (profile pulse t) (prim q)) s‖ ≤ 2 * (C * size pulse) := by
    intro s _
    unfold diff
    rw [iteratedDeriv_fun_sub (hc.contDiffAt.of_le (order _)) (hn.contDiffAt.of_le (order _)),
      iteratedDeriv_comp_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,two_mul]
    exact add_le_add (aux _) (aux _)
  simpa only [abs_of_pos ht] using! Times.odd_bound t (n+1) _ (by positivity : 0 ≤ 2 * (C * size pulse))
    (hc.sub hn) (fun s => by simp [F]) h (by rwa [abs_of_pos ht])

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function
open Flux.Jump (sp mk mk_time sp_mk mk_cont db)
open Current (size slice whole profile diff prim)
open scoped Topology ContDiff
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {d : Fin 4 → Module.End ℂ V} {J : Fin 4 → V} {D : Module.End ℂ V}
  {k R : ℕ} {u : Fin k → V} {x : Config k} {t T : ℝ} {w : E → ℝ}

def field (G : Points V) (v : V) (u : Fin k → V) (x : Config k) (s : ℝ) (a : E) :=
  G _ (Fin.cons (mk s a) x) (Fin.cons v u)

def Away (x : Config k) (w : E → ℝ) := ∀ i, sp (x i) ∉ tsupport w

theorem away (hR : 2 ≤ (R:ℝ)) (hx : ∀ i, ‖sp (x i)‖ < 3*(R:ℝ)/2) (μ : Fin 4) :
    Away x (db (cover R) μ) := fun i hi => (hx i).not_ge (outside hR hi)

theorem field_inj (hx : Injective x) {a : E} (ha : ∀ i, sp (x i) ≠ a) (s : ℝ) :
    Injective (Fin.cons (mk s a) x) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hx⟩
  rintro ⟨i,hi⟩
  exact ha i (by rw [hi,sp_mk])

theorem deriv_field (hd : Derives G d) (hx : Injective x) (u : Fin k → V) (v : V)
    {a : E} (ha : ∀ i, sp (x i) ≠ a) (s : ℝ) :
    HasDerivAt (fun r => field G v u x r a) (field G (d 3 v) u x s a) s := by
  have e := hd 3 v _ 0 (Fin.cons v u) _ (field_inj hx ha s)
  simp only [Fin.cons_zero,Fin.update_cons_zero] at e
  have eq (b : ℝ) : mk s a + b • axis 3 = mk (s+b) a := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [show Fin.last 3 = 3 from rfl,axis]
    | cast i => simp [axis,show i.castSucc ≠ 3 from Fin.castSucc_ne_last i]
  simp_rw [eq] at e
  have ee : HasDerivAt (fun b => field G v u x (s+b) a) (field G (d 3 v) u x s a) (s-s) := by
    rw [sub_self]; exact e
  have hc := HasDerivAt.scomp s (h := fun a => a - s) ee ((hasDerivAt_id' s).sub_const s)
  simpa only [comp_def, one_smul, show ∀ b : ℝ, s + (b-s) = b by intro; ring] using hc

theorem cont_field (H : RightAngles o G) (hx : Injective x) (u : Fin k → V) (v : V)
    (hw : Bump w) (ha : Away x w) :
    Continuous fun p : ℝ × E => w p.2 • field G v u x p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : p.2 ∈ tsupport w
  · have hi := field_inj hx (a := p.2) (fun i e => ha i (e.symm ▸ h)) p.1
    have hc : Continuous (fun z : ℝ × E => (Fin.cons (mk z.1 z.2) x : Config (k+1))) := by
      apply continuous_pi
      intro i
      cases i using Fin.cases
      · simpa only [Fin.cons_zero] using mk_cont
      · simp only [Fin.cons_succ]; exact continuous_const
    exact (hw.1.continuous.comp continuous_snd).continuousAt.smul
      ((Words.cont H hi (Fin.cons v u)).comp (f := fun z : ℝ × E => (Fin.cons (mk z.1 z.2) x : Config (k+1))) (hc.continuousAt (x := p)))
  refine (continuousAt_const (y := (0:ℂ))).congr ?_
  filter_upwards [(continuous_snd.continuousAt (x := p)).eventually
    ((isClosed_tsupport w).isOpen_compl.eventually_mem h)] with q hq
  simp [image_eq_zero_of_notMem_tsupport (show q.2 ∉ tsupport w from hq)]

theorem slice_diff (H : RightAngles o G) (hd : Derives G d) (hx : Injective x)
    (u : Fin k → V) (v : V) (hw : Bump w) (ha : Away x w) :
    ContDiff ℝ ∞ (slice (field G v u x) w) ∧
    ∀ n, iteratedDeriv n (slice (field G v u x) w) = slice (field G ((d 3)^[n] v) u x) w := by
  let f := fun n s a => w a • field G ((d 3)^[n] v) u x s a
  refine Current.tower f _ hw.2.isCompact (fun n => cont_field H hx u _ hw ha)
    (fun n t a h => by simp [f,image_eq_zero_of_notMem_tsupport h]) ?_
  intro n s a
  by_cases h : a ∈ tsupport w
  · have he (i) : sp (x i) ≠ a := fun e => ha i (e.symm ▸ h)
    simpa only [f,iterate_succ_apply'] using
      (deriv_field hd hx u ((d 3)^[n] v) he s).fun_const_smul (w a)
  simp [f,image_eq_zero_of_notMem_tsupport h]
  exact hasDerivAt_const _ _

def side (G : Points V) (J : Fin 4 → V) (u : Fin k → V) (x : Config k) (R : ℕ) (t : ℝ)
    (i : Fin 3) := diff (profile pulse t)
      (prim (slice (field G (J i.castSucc) u x) (db (cover R) i.castSucc)))

theorem side_eq (H : RightAngles o G) (hd : Derives G d) (hx : Injective x)
    (u : Fin k → V) (J : Fin 4 → V) (hR : 1 ≤ R) (ht : 0 < t) (hT : t ≤ T)
    (i : Fin 3) (ha : Away x (db (cover R) i.castSucc)) :
    (∫ p : Space, (gate t T (p 3) * db (cover R) i.castSucc (sp p)) •
      Flux.Bump.corr G J x u i.castSucc p) = side G J u x R t i T := by
  let W := db (cover R) i.castSucc
  let F := field G (J i.castSucc) u x
  have hw : Bump W := bump_db (wideNode _ _ coreBump outerBump R hR) _
  have hg := gate_bump ht hT
  have hi : Integrable (whole F (gate t T) W) (volume.prod volume) := by
    apply ((hg.1.continuous.comp continuous_fst).smul (cont_field H hx u (J i.castSucc) hw ha)).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (hg.2.isCompact.prod hw.2.isCompact) ?_
    intro p hp
    exact ⟨subset_tsupport _ (show gate t T p.1 ≠ 0 from fun e => hp (by simp [e])),
      subset_tsupport _ (show W p.2 ≠ 0 from fun e => hp (by simp [e]))⟩
  rw [Flux.Jump.split_integral _ 0,side,← parts ht hT (slice_diff H hd hx u _ hw ha).1,← Current.whole_eq hi]
  simp only [add_zero,mk_time,sp_mk,mul_smul]
  rfl

/-- The distant spatial integral is smooth, with uniform bounds obtained by changing the current label. -/
theorem side_bound (H : RightAngles o G) (hd : Derives G d) (hf : FarBounded G)
    (u : Fin k → V) (J : Fin 4 → V) {K : Set (Config k)} (hk : IsCompact K) (hi : ∀ x ∈ K, Injective x)
    (n : ℕ) (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, 0 < t → (1 + 4*((n+1:ℕ):ℝ))*t ≤ 1 →
    ∀ p : Site R, ∀ x ∈ K, ‖Times.L t (n+1) (side G J u (move p x) R t i) t‖ ≤ C * R^3 * t^(n+1) := by
  obtain ⟨B,hB,h⟩ := far_one H hf ((d 3)^[n] (J i.castSucc)) u hk hi
  let A := size Mass.outer * size (db core i.castSucc)
  have hA : 0 ≤ A := mul_nonneg (Current.size_nn _) (Current.size_nn _)
  have hP := Current.size_nn pulse
  refine ⟨((n+1:ℕ):ℝ) * (2 * (B*A*size pulse)),by positivity,?_⟩
  filter_upwards [h,inside hk,eventually_ge_atTop 2] with R h h' hr t ht ht' p x hx
  have hR : 1 ≤ R := by omega
  have hr' : 2 ≤ (R:ℝ) := by exact_mod_cast hr
  have hw := bump_db (wideNode _ _ coreBump outerBump R hR) i.castSucc
  obtain ⟨hc,he⟩ := slice_diff H hd (inj_move p (hi x hx)) u (J i.castSucc) hw (away hr' (h' p x hx) _)
  refine (cancel hc n (C := B * (A * R^3)) ?_ ht ht').trans (le_of_eq (by ring))
  intro s
  rw [he]
  refine (Current.norm_int_smul hw (C := B) ?_).trans
    (mul_le_mul_of_nonneg_left (db_size hR _) hB)
  intro a ha
  apply h p x hx
  rw [sp_mk]
  exact outside hr' (subset_tsupport _ ha)

end
end TargetReconstruction.Cone.Thin
