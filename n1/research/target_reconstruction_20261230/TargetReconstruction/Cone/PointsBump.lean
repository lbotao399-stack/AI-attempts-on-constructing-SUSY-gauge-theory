import TargetReconstruction.Cone.Tools

/-!
# Approximation of point words

The centers may approach their limits along different paths. Only the limiting
configuration has to be injective for the integral to converge.
-/

namespace TargetReconstruction.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff ComplexConjugate
noncomputable section

namespace PointLimit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {k : ℕ}

def mirror : Space ≃ₗᵢ[ℝ] Space where
  toFun x := !₂[x 0, x 1, x 2, -x 3]
  invFun x := !₂[x 0, x 1, x 2, -x 3]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]

theorem mirror_eq (x : Space) : mirror x = flip x := by
  change !₂[x 0, x 1, x 2, -x 3] = _
  ext i
  fin_cases i <;> simp [flip]
  ring

@[simp] theorem flip_time (x : Space) : flip x 3 = -x 3 := by simp [flip]; ring

@[simp] theorem twice (x : Space) : flip (flip x) = x := by
  simp only [flip, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]
  module

def bump (r : ℝ) : ContDiffBump (0 : Space) :=
  if h : 0 < r then ⟨r/2,r,by linarith,by linarith⟩ else ⟨1,2,by norm_num,by norm_num⟩

/-- Averaging a normalized bump with its time reflection makes the smearing commute with reflection. -/
def rho (r : ℝ) (a x : Space) : ℝ :=
  ((bump r).normed volume (x-a) + (bump r).normed volume (mirror (x-a))) / 2

theorem rho_smooth (r : ℝ) (a : Space) : ContDiff ℝ ∞ (rho r a) := by
  have h : ContDiff ℝ ∞ ((bump r).normed volume) := (bump r).contDiff_normed
  exact ((h.comp (contDiff_id.sub contDiff_const)).add
    (h.comp (mirror.contDiff.comp (contDiff_id.sub contDiff_const)))).div_const _

theorem rho_one (r : ℝ) (a : Space) : ∫ x, rho r a x = 1 := by
  let b := (bump r).normed volume
  unfold rho
  rw [integral_sub_right_eq_self (fun x => (b x + b (mirror x)) / 2) a]
  have h : Integrable b := (bump r).integrable_normed
  have h' : Integrable (fun x => b (mirror x)) := mirror.measurePreserving.integrable_comp_of_integrable h
  rw [integral_div, integral_add h h', mirror.measurePreserving.integral_comp
    mirror.toHomeomorph.measurableEmbedding b]
  simp [b, ContDiffBump.integral_normed]

theorem rho_pos (r : ℝ) (a x : Space) : 0 ≤ rho r a x :=
  div_nonneg (add_nonneg ((bump r).nonneg_normed _) ((bump r).nonneg_normed _)) (by norm_num)

theorem rho_dist {r : ℝ} (hr : 0 < r) {a x : Space} (hx : rho r a x ≠ 0) : dist x a ≤ r := by
  by_contra! h
  have zero (y : Space) (hy : r < ‖y‖) : (bump r).normed volume y = 0 := by
    by_contra he
    have : y ∈ Function.support ((bump r).normed volume) := he
    rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
    exact hy.not_ge (by simpa [bump, hr] using this.le)
  rw [dist_eq_norm] at h
  exact hx (by rw [rho, zero _ h, zero (mirror (x-a)) (by rw [mirror.norm_map]; exact h)]; norm_num)

def test (r : ℝ) (a : Space) : Test :=
  HasCompactSupport.toSchwartzMap (f := fun x => (rho r a x : ℂ))
    (by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a (bump r).rOut)
      intro x hx
      simp only [Function.mem_support, ne_eq, ofReal_eq_zero] at hx
      by_cases h : 0 < r
      · simpa [Metric.mem_closedBall, bump, h] using rho_dist h hx
      · have e : rho r a x = rho 2 a x := by simp [rho,bump,h]
        rw [e] at hx
        simpa [Metric.mem_closedBall, bump,h] using rho_dist (by norm_num : (0:ℝ) < 2) hx)
    (ofRealCLM.contDiff.comp (rho_smooth _ _))

theorem test_dist {r : ℝ} (hr : 0 < r) {a x : Space} (hx : x ∈ tsupport (test r a)) :
    |x 3 - a 3| ≤ r := by
  have h : x ∈ Metric.closedBall a r := by
    refine closure_minimal (s := Function.support (test r a)) (fun y hy => rho_dist hr ?_) Metric.isClosed_closedBall hx
    exact fun e => hy (show (rho r a y : ℂ) = 0 by rw [e, ofReal_zero])
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  simpa using (PiLp.norm_apply_le (x-a) 3).trans h

def smear (r : ℝ) (w : PWord V) : Word V := w.map fun e => (e.1, test r e.2)

theorem reflected (o : Ops V) (r : ℝ) (w : PWord V) :
    Reflected o (smear r w) (smear r (refl o w)) := by
  simp only [Reflected, smear, refl, List.map_reverse, List.reverse_reverse, List.map_map,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_iff_get.mpr
  refine ⟨rfl, fun i hi _ => ⟨rfl, fun x => ?_⟩⟩
  generalize w.get ⟨i,hi⟩ = e
  change (rho r (flip e.2) (flip x) : ℂ) = conj (rho r e.2 x : ℂ)
  have h : flip x - flip e.2 = mirror (x-e.2) := by rw [map_sub, mirror_eq, mirror_eq]
  have d (y : Space) : mirror (mirror y) = y := by rw [mirror_eq, mirror_eq, twice]
  simp only [rho,h,d,conj_ofReal,add_comm]

theorem inj_open (k : ℕ) : IsOpen {x : Fin k → Space | Function.Injective x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, Function.Injective y
  have hn : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → y i ≠ y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    exact ((isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem
      (show x i ≠ x j from fun he => hij (hx he))).mono fun _ hy _ => hy
  exact hn.mono fun _ hy _ _ he => by_contra fun h => hy _ _ h he

theorem value_fn (G : Points V) (a : Fin k → V × Test) :
    value G (List.ofFn a) = ∫ x : Fin k → Space, (∏ i, (a i).2 (x i)) * G k x (fun i => (a i).1) := by
  suffices ∀ w : Word V, ∀ h : w.length = k, (∀ i, w.get i = a (Fin.cast h i)) →
      value G w = ∫ x : Fin k → Space, (∏ i, (a i).2 (x i)) * G k x (fun i => (a i).1) from
    this _ List.length_ofFn (List.get_ofFn a)
  rintro w rfl he
  unfold value
  rw [show w.get = a from funext he]

theorem corr_fn (G : Points V) (a : Fin k → V × Space) :
    corr G (List.ofFn a) = G k (fun i => (a i).2) (fun i => (a i).1) := by
  suffices ∀ w : PWord V, ∀ h : w.length = k, (∀ i, w.get i = a (Fin.cast h i)) →
      corr G w = G k (fun i => (a i).2) (fun i => (a i).1) from
    this _ List.length_ofFn (List.get_ofFn a)
  rintro w rfl he
  unfold corr
  rw [show w.get = a from funext he]

/-- Product bumps with moving centers converge to evaluation away from the diagonals. -/
theorem limit_aux (h : RightAngles o G) (v : Fin k → V) (a : ℝ → Fin k → Space)
    (ha : Continuous a) (hx : Function.Injective (a 0)) :
    Tendsto (fun r => ∫ y : Fin k → Space, (∏ i, rho r (a r i) (y i)) • G k y v)
      (𝓝[>] 0) (𝓝 (G k (a 0) v)) := by
  let F := fun y => G k y v
  have hc : ContinuousAt F (a 0) := (h.smooth k v).continuousOn.continuousAt ((inj_open k).mem_nhds hx)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hd'⟩ := Metric.eventually_nhds_iff.mp
    (((inj_open k).eventually_mem hx).and (hc.eventually (Metric.ball_mem_nhds _ (half_pos he))))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (half_pos hd),
    (ha.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually (Metric.ball_mem_nhds (a 0) (half_pos hd))] with r hr hr' har
  change 0 < r at hr
  let K := Metric.closedBall (a r) r
  let W := fun y : Fin k → Space => ∏ i, rho r (a r i) (y i)
  have hs (y) (hy : y ∉ K) : W y = 0 := by
    by_contra hn
    apply hy
    exact (dist_pi_le_iff hr.le).mpr fun i => rho_dist hr fun e => hn (Finset.prod_eq_zero (Finset.mem_univ i) e)
  have hm : (∫ y in K, W y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    exact (integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => Space) (fun i => rho r (a r i))).trans (by simp [rho_one])
  have hp (y) (hy : y ∈ K) : Function.Injective y ∧ dist (F y) (F (a 0)) < ε/2 := by
    apply hd'
    exact (dist_triangle _ (a r) _).trans_lt (by
      change dist y (a r) ≤ r at hy
      change dist (a r) (a 0) < δ/2 at har
      linarith [hr'.2])
  have cw : Continuous W := continuous_finsetProd _ fun i _ => (rho_smooth r _).continuous.comp (continuous_apply i)
  have ci : ContinuousOn F K := (h.smooth k v).continuousOn.mono fun y hy => (hp y hy).1
  have ck : IsCompact K := isCompact_closedBall _ _
  have iw : IntegrableOn W K := cw.continuousOn.integrableOn_compact ck
  have iF : IntegrableOn (fun y => W y • F y) K := (cw.continuousOn.smul ci).integrableOn_compact ck
  change dist (∫ y, W y • F y) (F (a 0)) < ε
  have e : (∫ y in K, W y • F (a 0)) = F (a 0) := by rw [integral_smul_const, hm, one_smul]
  rw [dist_eq_norm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (f := fun y => W y • F y) (by intro y hy; rw [hs y hy, zero_smul])]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  calc
    _ = ‖∫ y in K, (W y • F y - W y • F (a 0))‖ := by rw [integral_sub iF (iw.smul_const _), e]
    _ ≤ ∫ y in K, W y * (ε / 2) := by
      apply norm_integral_le_of_norm_le (iw.mul_const _)
      filter_upwards [ae_restrict_mem ck.measurableSet] with y hy
      have hn : 0 ≤ W y := Finset.prod_nonneg fun _ _ => rho_pos _ _ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hn, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hp _ hy).2.le hn
    _ = _ := by rw [integral_mul_const, hm, one_mul]

/-- A path keeps the labels fixed while the points vary continuously. -/
abbrev Paths (V : Type) := List (V × C(ℝ, Space))

def eval (w : Paths V) (r : ℝ) : PWord V := w.map fun e => (e.1, e.2 r)

theorem limit (h : RightAngles o G) (w : Paths V) (hw : Apart (eval w 0)) :
    Tendsto (fun r => value G (smear r (eval w r))) (𝓝[>] 0) (𝓝 (corr G (eval w 0))) := by
  obtain ⟨n, a, rfl⟩ : ∃ n, ∃ a : Fin n → V × C(ℝ, Space), w = List.ofFn a := ⟨_, w.get, (List.ofFn_get _).symm⟩
  simp only [eval, smear, List.map_ofFn, value_fn, corr_fn, Function.comp_apply] at *
  simp only [Apart, places, List.map_ofFn, List.nodup_ofFn, Function.comp_def] at hw
  have hh := limit_aux h (fun i => (a i).1) (fun r i => (a i).2 r)
    (continuous_pi fun i => (a i).2.continuous) hw
  simp only [Complex.real_smul, ofReal_prod] at hh
  exact hh

end PointLimit
end
end TargetReconstruction.Cone
