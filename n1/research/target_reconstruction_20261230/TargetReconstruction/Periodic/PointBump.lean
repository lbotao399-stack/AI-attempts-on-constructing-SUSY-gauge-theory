import TargetReconstruction.Periodic.Nodes

/-! # Approximation of point evaluations by radial test functions -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Point
variable {V : Type}

variable {k : ℕ}

/-- A smooth cutoff applied to squared distance. -/
def cutoff (r : ℝ) : ContDiffBump (0 : ℝ) :=
  if h : 0 < r then ⟨r^2/2,r^2,by positivity,by nlinarith⟩ else ⟨1,2,by norm_num,by norm_num⟩

def raw (r : ℝ) (x : Space) : ℝ := cutoff r (‖x‖^2)

theorem raw_smooth (r : ℝ) : ContDiff ℝ ∞ (raw r) :=
  (cutoff r).contDiff.comp (contDiff_id.norm_sq ℝ)

theorem raw_dist {r : ℝ} (hr : 0 < r) {x : Space} (hx : raw r x ≠ 0) : ‖x‖ ≤ r := by
  by_contra! h
  apply hx
  apply (cutoff r).zero_of_le_dist
  simp [cutoff,hr]
  nlinarith

theorem raw_one {r : ℝ} (hr : 0 < r) : 0 < ∫ x, raw r x := by
  refine (raw_smooth r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) ?_)
    (fun _ => (cutoff r).nonneg) (x := 0) ?_
  · intro x hx
    simpa [Metric.mem_closedBall] using raw_dist hr (x := x) hx
  · have he : raw r 0 = 1 := (cutoff r).one_of_mem_closedBall (by
      simp [Metric.mem_closedBall,(cutoff r).rIn_pos.le])
    rw [he]; norm_num

def rho (r : ℝ) (a x : Space) : ℝ := raw r (x-a) / ∫ y, raw r y

theorem rho_smooth (r : ℝ) (a : Space) : ContDiff ℝ ∞ (rho r a) :=
  ((raw_smooth r).comp (contDiff_id.sub contDiff_const)).div_const _

theorem rho_one {r : ℝ} (hr : 0 < r) (a : Space) : ∫ x, rho r a x = 1 := by
  unfold rho
  rw [integral_div,integral_sub_right_eq_self,div_self (raw_one hr).ne']

theorem rho_pos {r : ℝ} (hr : 0 < r) (a x : Space) : 0 ≤ rho r a x :=
  div_nonneg (cutoff r).nonneg (raw_one hr).le

theorem rho_dist {r : ℝ} (hr : 0 < r) {a x : Space} (hx : rho r a x ≠ 0) : dist x a ≤ r := by
  rw [dist_eq_norm]
  exact raw_dist hr fun he => hx (by simp [rho,he])

theorem compact {r : ℝ} (hr : 0 < r) (a : Space) :
    HasCompactSupport (fun x => (rho r a x : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a r) ?_
  intro x hx
  exact rho_dist hr fun he => hx (show (rho r a x : ℂ) = 0 by simp [he])

def test (r : ℝ) (a : Space) : Test :=
  if h : 0 < r then (compact h a).toSchwartzMap (ofRealCLM.contDiff.comp (rho_smooth _ _)) else 0

theorem test_apply {r : ℝ} (hr : 0 < r) (a x : Space) : test r a x = (rho r a x : ℂ) := by
  rw [test,dif_pos hr]; rfl

theorem test_dist {r : ℝ} (hr : 0 < r) {a x : Space} (hx : x ∈ tsupport (test r a)) :
    |x 3 - a 3| ≤ r := by
  have h : x ∈ Metric.closedBall a r := by
    refine closure_minimal (s := Function.support (test r a)) (fun y hy => rho_dist hr ?_) Metric.isClosed_closedBall hx
    exact fun e => hy (by rw [test_apply hr,e,ofReal_zero])
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  simpa using (PiLp.norm_apply_le (x-a) 3).trans h

def smear (r : ℝ) (y : Fin k → Space) (v : Fin k → V) : Word V :=
  List.ofFn fun i => (v i,test r (y i))

variable [AddCommGroup V] [Module ℂ V] {G : Points V}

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

/-- Product bumps with moving centers converge to evaluation away from the diagonals. -/
theorem limit_aux (h : ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y}) (v : Fin k → V) (a : ℝ → Fin k → Space)
    (ha : Continuous a) (hx : Function.Injective (a 0)) :
    Tendsto (fun r => ∫ y : Fin k → Space, (∏ i, rho r (a r i) (y i)) • G k y v)
      (𝓝[>] 0) (𝓝 (G k (a 0) v)) := by
  let F := fun y => G k y v
  have hc : ContinuousAt F (a 0) := (h k v).continuousOn.continuousAt ((inj_open k).mem_nhds hx)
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
    exact (integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => Space) (fun i => rho r (a r i))).trans (by simp [rho_one hr])
  have hp (y) (hy : y ∈ K) : Function.Injective y ∧ dist (F y) (F (a 0)) < ε/2 := by
    apply hd'
    exact (dist_triangle _ (a r) _).trans_lt (by
      change dist y (a r) ≤ r at hy
      change dist (a r) (a 0) < δ/2 at har
      linarith [hr'.2])
  have cw : Continuous W := continuous_finsetProd _ fun i _ => (rho_smooth r _).continuous.comp (continuous_apply i)
  have ci : ContinuousOn F K := (h k v).continuousOn.mono fun y hy => (hp y hy).1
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
      have hn : 0 ≤ W y := Finset.prod_nonneg fun _ _ => rho_pos hr _ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hn, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hp _ hy).2.le hn
    _ = _ := by rw [integral_mul_const, hm, one_mul]

theorem limit (h : ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y})
    (v : Fin k → V) {y : Fin k → Space} (hy : Function.Injective y) :
    Tendsto (fun r => value G (smear r y v)) (𝓝[>] 0) (𝓝 (G k y v)) := by
  refine (limit_aux (G := G) h v (fun _ => y) continuous_const hy).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [smear,value_fn,test_apply (show 0 < r from hr),Complex.real_smul,ofReal_prod]

end Point
end
end TargetReconstruction.Periodic
