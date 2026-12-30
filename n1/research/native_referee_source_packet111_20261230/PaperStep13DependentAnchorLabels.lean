import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith

/-! Adapted from #2119 FittedCoupling/Series.lean exact f2d69305.
Actual complete coefficient labels may have different spaces at
different anchors. The sum of signed ordered terms is estimated AFTER
each actual row has its own anchor absolute bound. The number of
anchors pays only convergence, not the returned uniform coefficient
price. -/
noncomputable section
open Filter Metric Set Topology
namespace Paper.Step13DependentAnchorLabels
variable {O I:Type*} [Fintype O] [Nonempty O]
  {E:O→Type*} [∀ o,NormedAddCommGroup (E o)]

structure Budget (a:I→(∀ o,E o)) (M:ℝ):Prop where
  subtotal:∀ s:Finset I,‖∑ i∈s,a i‖≤M
  total:∃ B:ℝ,∀ s:Finset I,∑ i∈s,‖a i‖≤B

theorem anchor_budget {a:I→(∀ o,E o)} {M:ℝ}
    (h:∀ o,∀ s:Finset I,∑ i∈s,‖a i o‖≤M):Budget a M:=by
  classical
  constructor
  · intro s
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro o
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (h o s)
  · refine ⟨∑ _ : O,M,fun s=>?_⟩
    calc
      _≤∑ i∈s,∑ o:O,‖a i o‖:=by
        apply Finset.sum_le_sum
        intro i _
        apply (pi_norm_le_iff_of_nonempty _).mpr
        intro o
        exact Finset.single_le_sum (f:=fun k=>‖a i k‖)
          (fun _ _=>norm_nonneg _) (Finset.mem_univ o)
      _=∑ o:O,∑ i∈s,‖a i o‖:=Finset.sum_comm
      _≤_:=Finset.sum_le_sum fun o _=>h o s

variable [∀ o,CompleteSpace (E o)]
omit [Nonempty O] in
theorem label_summable {a:I→(∀ o,E o)} {M:ℝ} (hb:Budget a M):Summable a:=by
  obtain ⟨_,bound⟩:=hb.total
  exact (summable_of_sum_le (fun _=>norm_nonneg _) bound).of_norm

omit [Nonempty O] in
theorem label_bound {a:I→(∀ o,E o)} {M:ℝ} (hb:Budget a M):‖∑' i,a i‖≤M:=
  le_of_tendsto (label_summable hb).hasSum.norm (Eventually.of_forall hb.subtotal)

variable [∀ o,NormedSpace ℂ (E o)] {U:Set ℂ}

omit [Nonempty O] [∀ (o : O), CompleteSpace (E o)] in
/-- True fixed label net, pointwise absolute bound and uniformly
bounded partial sums give a locally uniform analytic sum. -/
theorem disk_modulus {x:ℂ} {R M:ℝ} (hR:0<R)
    {f:ℂ→(∀ o,E o)} (hd:DifferentiableOn ℂ f (ball x R))
    (hb:∀ z∈ball x R,‖f z‖≤M) {z:ℂ} (hz:z∈ball x R):
    dist (f z) (f x)≤(M+M+1)/R*dist z x:=by
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball hd _ hz
  intro y hy
  rw [mem_closedBall,dist_eq_norm]
  exact ((norm_sub_le _ _).trans_lt
    ((add_le_add (hb y hy) (hb x (mem_ball_self hR))).trans_lt (by linarith))).le

omit [Nonempty O] [∀ (o : O), CompleteSpace (E o)] in
theorem bounded_lists {p:Filter I} [p.NeBot] {F:I→ℂ→(∀ o,E o)} {f:ℂ→(∀ o,E o)}
    (ho:IsOpen U) (hd:∀ i,DifferentiableOn ℂ (F i) U)
    {M:ℝ} (hb:∀ i,∀ z∈U,‖F i z‖≤M)
    (hl:∀ z∈U,Tendsto (fun i=>F i z) p (𝓝 (f z))):
    TendstoLocallyUniformlyOn F f p U:=by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨R,hR,hu⟩:=Metric.isOpen_iff.mp ho x hx
  let K:=(M+M+1)/R
  have osc (i:I) (z) (hz:z∈ball x R):dist (F i z) (F i x)≤K*dist z x:=
    disk_modulus hR ((hd i).mono hu) (fun y hy=>hb i y (hu hy)) hz
  have small:{z|K*dist z x<ε/3}∈𝓝 x:=by
    have h:Continuous (fun z:ℂ=>K*dist z x):=by fun_prop
    exact h.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by
      simpa using div_pos hε (by norm_num : (0:ℝ)<3)))
  refine ⟨ball x R∩{z|K*dist z x<ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x hR) small),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hl x hx) (ε/3) (by positivity)] with i hi
  rintro z ⟨hz,hsmall⟩
  change K*dist z x<ε/3 at hsmall
  have limit:dist (f z) (f x)≤K*dist z x:=
    le_of_tendsto ((hl z (hu hz)).dist (hl x hx)) (Eventually.of_forall (fun j=>osc j z hz))
  have h1:=(osc i z hz).trans_lt hsmall
  have h2:=dist_triangle (f z) (f x) (F i z)
  have h3:=dist_triangle (f x) (F i x) (F i z)
  rw [dist_comm (f x) (F i x),dist_comm (F i x) (F i z)] at h3
  linarith

theorem anchor_label_holomorphic (ho:IsOpen U) {a:I→ℂ→(∀ o,E o)}
    (hd:∀ i,DifferentiableOn ℂ (a i) U) {M:ℝ}
    (hb:∀ z∈U,∀ o,∀ s:Finset I,∑ i∈s,‖a i z o‖≤M):
    DifferentiableOn ℂ (fun z=>∑' i,a i z) U:=by
  let F (s:Finset I) (z:ℂ):=∑ i∈s,a i z
  have hF (s:Finset I):DifferentiableOn ℂ (F s) U:=by
    have h:DifferentiableOn ℂ (∑ i∈s,a i) U:=DifferentiableOn.sum (fun i _=>hd i)
    have e:(∑ i∈s,a i)=F s:=by funext z; simp [F]
    rw [←e]
    exact h
  have bF (s:Finset I) (z) (hz:z∈U):‖F s z‖≤M:=(anchor_budget (hb z hz)).subtotal s
  have lF (z) (hz:z∈U):Tendsto (fun s=>F s z) atTop (𝓝 (∑' i,a i z)):=
    (label_summable (anchor_budget (hb z hz))).hasSum
  exact (bounded_lists ho hF bF lF).differentiableOn (Eventually.of_forall hF) ho

end Paper.Step13DependentAnchorLabels
#print axioms Paper.Step13DependentAnchorLabels.anchor_budget
#print axioms Paper.Step13DependentAnchorLabels.label_summable
#print axioms Paper.Step13DependentAnchorLabels.label_bound
#print axioms Paper.Step13DependentAnchorLabels.disk_modulus
#print axioms Paper.Step13DependentAnchorLabels.bounded_lists
#print axioms Paper.Step13DependentAnchorLabels.anchor_label_holomorphic
