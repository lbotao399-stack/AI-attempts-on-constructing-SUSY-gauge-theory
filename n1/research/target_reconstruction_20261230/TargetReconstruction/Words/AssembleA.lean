import TargetReconstruction.Words.Nodes
import TargetReconstruction.Periodic.PointBump

/-!
A local kernel gives the limit on arbitrary profiles. Radial profiles then give
uniqueness and transfer linearity in each label to the limit.
-/

namespace TargetReconstruction.Words.Assembly
open Complex MeasureTheory Filter Paper TargetReconstruction.Periodic
open scoped Topology ContDiff SchwartzMap
noncomputable section

variable {V : Type} {k : ℕ} {W : Word V → ℂ}
  {x y : Fin k → Space} {v : Fin k → V} {ρ : ℝ}

theorem slot {A B : Type} (f : A → Fin k → B) (i : Fin k)
    (h : ∀ a b j, j ≠ i → f a j = f b j) (b : A) :
    ∃ u u' : List B, ∀ a, List.ofFn (f a) = u ++ f a i :: u' := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨[], List.ofFn (fun j : Fin k => f b j.succ), fun a => ?_⟩
      rw [List.ofFn_succ, List.nil_append]
      exact congrArg (f a 0 :: ·) (congrArg List.ofFn
        (funext fun j => h a b j.succ (Fin.succ_ne_zero j)))
    | succ i =>
      obtain ⟨u,u',hu⟩ := ih (fun a j => f a j.succ) i
        (fun a c j hj => h a c _ (by simpa using hj))
      refine ⟨f b 0 :: u,u',fun a => ?_⟩
      rw [List.ofFn_succ, h a b 0 (Fin.succ_ne_zero i).symm]
      exact congrArg (f b 0 :: ·) (hu a)

theorem ball_eq (y : Fin k → Space) (hr : 0 < ρ) :
    {x | ∀ j, x j ∈ Metric.ball (y j) ρ} = Metric.ball y ρ :=
  Set.ext fun _ => (dist_pi_lt_iff hr).symm

theorem point {H : (Fin k → Space) → ℂ} (hr : 0 < ρ)
    (h : IsKernel y ρ (fun g => W (word v g)) H) (hx : x ∈ Metric.ball y ρ) :
    IsPointValue W x v (H x) := by
  obtain ⟨hc,hl⟩ := h
  rw [ball_eq y hr] at hc
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hc.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hx)).eventually
      (Metric.ball_mem_nhds _ he))
  let r := min (δ/2) ((ρ - dist x y)/2)
  have hdxy := Metric.mem_ball.mp hx
  have hr' : 0 < r := lt_min (half_pos hd) (half_pos (sub_pos.mpr hdxy))
  have hsum : r + dist x y < ρ := by linarith [min_le_right (δ/2) ((ρ - dist x y)/2)]
  refine ⟨r,hr',fun η hη => ?_⟩
  have hn : Near y ρ η := by
    intro j z hz
    have h1 := Metric.mem_closedBall.mp ((hη j).1 hz)
    have h2 := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist x y)) j
    exact Metric.mem_closedBall.mpr ((dist_triangle _ (x j) _).trans
      ((add_le_add h1 h2).trans hsum.le))
  let K := Metric.closedBall x r
  let P := fun z : Fin k → Space => ∏ j, η j (z j)
  have hs (z) (hz : z ∉ K) : P z = 0 := by
    by_contra hp
    apply hz
    refine (dist_pi_le_iff hr'.le).mpr fun j => (hη j).1 (subset_tsupport _ ?_)
    exact fun e => hp (Finset.prod_eq_zero (Finset.mem_univ j) e)
  have hm : (∫ z in K, P z) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    exact (integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => Space)
      (fun j => ⇑(η j))).trans (by simp [fun j => (hη j).2.2])
  have hp : (∫ z in K, ‖P z‖) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ofReal_one, ← hm]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    simp only [P, norm_prod, ofReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    obtain ⟨a,ha,ha'⟩ := (hη j).2.1 (z j)
    rw [ha',Complex.norm_real,Real.norm_of_nonneg ha]
  have ck : IsCompact K := isCompact_closedBall _ _
  have cp : Continuous P := continuous_finsetProd _ fun j _ =>
    (η j).continuous.comp (continuous_apply j)
  have ch : ContinuousOn H K := hc.continuousOn.mono fun z hz =>
    Metric.mem_ball.mpr ((dist_triangle z x y).trans_lt
      (lt_of_le_of_lt (add_le_add_left (Metric.mem_closedBall.mp hz) _) hsum))
  have ip : IntegrableOn P K := cp.continuousOn.integrableOn_compact ck
  have ih : IntegrableOn (fun z => P z * H z) K :=
    (cp.continuousOn.mul ch).integrableOn_compact ck
  change ‖W (word v η) - H x‖ ≤ ε
  have hw : W (word v η) = ∫ z, P z * H z := hl η hn
  rw [hw, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (f := fun z => P z * H z) (by intro z hz; rw [hs z hz, zero_mul])]
  calc
    _ = ‖∫ z in K, (P z * H z - P z * H x)‖ := by
      rw [integral_sub ih (ip.mul_const _), integral_mul_const, hm, one_mul]
    _ ≤ ∫ z in K, ‖P z‖ * ε := by
      apply norm_integral_le_of_norm_le (ip.norm.mul_const _)
      filter_upwards [ae_restrict_mem ck.measurableSet] with z hz
      rw [← mul_sub, norm_mul, ← dist_eq_norm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (Metric.mem_ball.mp (hδ (show dist z x < δ from
        (Metric.mem_closedBall.mp hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd))))).le
    _ = ε := by rw [integral_mul_const, hp, one_mul]

theorem radial {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (a : Space) :
    ProfileAt R a (Point.test r a) := by
  refine ⟨?_,fun z => ⟨_, Point.rho_pos hr a z, Point.test_apply hr a z⟩,?_⟩
  · refine closure_minimal ?_ Metric.isClosed_closedBall
    intro z hz
    exact Metric.mem_closedBall.mpr ((Point.rho_dist hr (a := a) (x := z)
      fun e => hz (by rw [Point.test_apply hr,e,ofReal_zero])).trans hrR)
  · simp only [Point.test_apply hr, integral_complex_ofReal, Point.rho_one hr, ofReal_one]

theorem limit {L : ℂ} (h : IsPointValue W x v L) :
    Tendsto (fun r => W (Point.smear r x v)) (𝓝[>] 0) (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨r,hr,hη⟩ := h _ (half_pos he)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hη _ (fun i => radial ht.1 ht.2.le (x i))) (half_lt_self he)

theorem disjoined (hx : Function.Injective x) (v : Fin k → V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Disjoined (Point.smear r x v) := by
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i < j → 2*r < dist (x i) (x j) := by
    simp only [eventually_all]
    intro i j hij
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr (hx.ne hij.ne)))] with r hr
    linarith [hr.2]
  filter_upwards [hs,self_mem_nhdsWithin] with r h hr
  change 0 < r at hr
  have hb := fun i => (radial hr le_rfl (x i)).1
  refine ⟨?_, List.pairwise_ofFn.mpr ?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hb i)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hi := Metric.mem_closedBall.mp (hb i hz)
    have hj := Metric.mem_closedBall.mp (hb j hz')
    rw [dist_comm] at hi
    linarith [dist_triangle (x i) z (x j), h i j hij]

variable [AddCommGroup V] [Module ℂ V]

theorem labels (laws : SmearedLaws W) (loc : LocalKernels W) (hx : Function.Injective x) :
    ∀ v, IsPointValue W x v (pointsOf W k x v) := by
  have ex (v : Fin k → V) : ∃ L, IsPointValue W x v L := by
    obtain ⟨r,hr,H,h⟩ := loc k x v hx
    exact ⟨H x, point hr h (Metric.mem_ball_self hr)⟩
  choose F hF using ex
  have lin [DecidableEq (Fin k)] (m : Fin k → V) (i : Fin k) (z : ℂ) (a b : V) :
      F (Function.update m i (z • a + b)) =
      z * F (Function.update m i a) + F (Function.update m i b) := by
    refine tendsto_nhds_unique_of_eventuallyEq (limit (hF _))
      (((limit (hF _)).const_mul z).add (limit (hF _))) ?_
    filter_upwards [disjoined hx (Function.update m i a)] with r hd
    obtain ⟨u,u',hu⟩ := slot (fun c j => (Function.update m i c j, Point.test r (x j))) i
      (by intro c d j hj; simp [hj]) a
    change ∀ c, Point.smear r x (Function.update m i c) =
      u ++ (Function.update m i c i, Point.test r (x i)) :: u' at hu
    simp only [Function.update_self] at hu
    rw [hu] at hd
    simp only [hu]
    exact laws.linear_label u u' z a b _ hd
  let M : MultilinearMap ℂ (fun _ : Fin k => V) ℂ :=
    { toFun := F
      map_update_add' := by
        intro _ m i a b
        simpa only [one_smul,one_mul] using lin m i 1 a b
      map_update_smul' := by
        intro _ m i z a
        have hz := lin m i 1 0 0
        simp only [smul_zero,add_zero,one_mul] at hz
        have h0 : F (Function.update m i 0) = 0 := by
          exact add_left_cancel (by rw [add_zero]; exact hz.symm)
        simpa only [add_zero,h0,smul_eq_mul] using lin m i z a 0 }
  have hex : Function.Injective x ∧ ∃ N : MultilinearMap ℂ (fun _ : Fin k => V) ℂ,
      ∀ v, IsPointValue W x v (N v) := ⟨hx,M,hF⟩
  rw [pointsOf, dif_pos hex]
  exact hex.2.choose_spec

theorem agree (laws : SmearedLaws W) (loc : LocalKernels W)
    {H : (Fin k → Space) → ℂ} (hr : 0 < ρ)
    (h : IsKernel y ρ (fun g => W (word v g)) H)
    (hx : x ∈ Metric.ball y ρ) (hi : Function.Injective x) :
    pointsOf W k x v = H x :=
  tendsto_nhds_unique (limit (labels laws loc hi v)) (limit (point hr h hx))

theorem smooth (laws : SmearedLaws W) (loc : LocalKernels W) (k : ℕ) (v : Fin k → V) :
    ContDiffOn ℝ ∞ (fun x => pointsOf W k x v) {x | Function.Injective x} := by
  intro y hy
  obtain ⟨r,hr,H,h⟩ := loc k y v hy
  have hc := h.1
  rw [ball_eq y hr] at hc
  apply ContDiffAt.contDiffWithinAt
  apply (hc.contDiffAt (Metric.ball_mem_nhds y hr)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds y hr, (Point.inj_open k).mem_nhds hy] with x hx hi
  exact agree laws loc hr h hx hi

end
end TargetReconstruction.Words.Assembly
