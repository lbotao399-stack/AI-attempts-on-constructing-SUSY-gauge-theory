import Mathlib

/-!
# Holomorphic readings from estimates on finite lists

The bounds below are on sums evaluated at the same parameter. The labels
maximizing the readings are allowed to change with the parameter.
No summable list of individual suprema is needed.
-/

noncomputable section

open Filter Metric Set Topology

namespace FittedCoupling

variable {E : Type*} [NormedAddCommGroup E]
  {ι : Type*} {U : Set ℂ}

section

variable [NormedSpace ℂ E]

/-- A common modulus for the finite lists near any one point of the line. -/
theorem disk_modulus {x : ℂ} {R M : ℝ} (hR : 0 < R)
    {f : ℂ → E} (hd : DifferentiableOn ℂ f (ball x R))
    (hb : ∀ z ∈ ball x R, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ ball x R) :
    dist (f z) (f x) ≤ (M + M + 1) / R * dist z x := by
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball hd _ hz
  intro y hy
  rw [mem_ball, dist_eq_norm]
  exact (norm_sub_le _ _).trans_lt
    ((add_le_add (hb y hy) (hb x (mem_ball_self hR))).trans_lt (by linarith))

/-- A pointwise limit of uniformly bounded holomorphic lists on an open
line domain converges locally uniformly. This also applies to nets. -/
theorem bounded_lists {p : Filter ι} [p.NeBot] {F : ι → ℂ → E} {f : ℂ → E}
    (ho : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (F i) U)
    {M : ℝ} (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M)
    (hl : ∀ z ∈ U, Tendsto (fun i => F i z) p (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f p U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨R, hR, hu⟩ := Metric.isOpen_iff.mp ho x hx
  let K := (M + M + 1) / R
  have osc (i : ι) (z) (hz : z ∈ ball x R) : dist (F i z) (F i x) ≤ K * dist z x :=
    disk_modulus hR ((hd i).mono hu) (fun y hy => hb i y (hu hy)) hz
  have small : {z | K * dist z x < ε / 3} ∈ 𝓝 x := by
    have h : Continuous (fun z : ℂ => K * dist z x) := by fun_prop
    exact h.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by
      simpa using div_pos hε (by norm_num : (0 : ℝ) < 3)))
  refine ⟨ball x R ∩ {z | K * dist z x < ε / 3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x hR) small), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hl x hx) (ε/3) (by positivity)] with i hi
  rintro z ⟨hz, hsmall⟩
  change K * dist z x < ε / 3 at hsmall
  have limit : dist (f z) (f x) ≤ K * dist z x :=
    le_of_tendsto ((hl z (hu hz)).dist (hl x hx)) (Eventually.of_forall (fun j => osc j z hz))
  have h1 := (osc i z hz).trans_lt hsmall
  have h2 := dist_triangle (f z) (f x) (F i z)
  have h3 := dist_triangle (f x) (F i x) (F i z)
  rw [dist_comm (f x) (F i x), dist_comm (F i x) (F i z)] at h3
  linarith

end

/-- Only the partial sums must have the uniform price M. For the
absolute convergence check the auxiliary bound B may depend on the
parameter and the number of sites. -/
structure Budget {ι E : Type*} [NormedAddCommGroup E] (a : ι → E) (M : ℝ) : Prop where
  subtotal : ∀ s : Finset ι, ‖∑ i ∈ s, a i‖ ≤ M
  total : ∃ B : ℝ, ∀ s : Finset ι, ∑ i ∈ s, ‖a i‖ ≤ B

theorem absolute_budget {a : ι → E} {M : ℝ}
    (hb : ∀ s : Finset ι, ∑ i ∈ s, ‖a i‖ ≤ M) : Budget a M :=
  ⟨fun s => (norm_sum_le _ _).trans (hb s), M, hb⟩

/-- Sum at an anchor first and only then take the maximum over sites.
The cardinality loss is confined to the disposable convergence check. -/
theorem anchor_budget {O : Type*} [Fintype O] [Nonempty O]
    {a : ι → O → E} {M : ℝ}
    (h : ∀ o, ∀ s : Finset ι, ∑ i ∈ s, ‖a i o‖ ≤ M) : Budget a M := by
  classical
  constructor
  · intro s
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro o
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (h o s)
  · refine ⟨∑ _ : O, M, fun s => ?_⟩
    calc
      _ ≤ ∑ i ∈ s, ∑ o : O, ‖a i o‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply (pi_norm_le_iff_of_nonempty _).mpr
        intro o
        exact Finset.single_le_sum (f := fun k => ‖a i k‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ o)
      _ = ∑ o : O, ∑ i ∈ s, ‖a i o‖ := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun o _ => h o s

variable [CompleteSpace E]

theorem label_summable {a : ι → E} {M : ℝ} (hb : Budget a M) : Summable a := by
  obtain ⟨_, bound⟩ := hb.total
  exact (summable_of_sum_le (fun _ => norm_nonneg _) bound).of_norm

theorem label_bound {a : ι → E} {M : ℝ} (hb : Budget a M) : ‖∑' i, a i‖ ≤ M :=
  le_of_tendsto (label_summable hb).hasSum.norm (Eventually.of_forall hb.subtotal)

variable [NormedSpace ℂ E]

/-- Holomorphy of the sum over a fixed set of labels, including a
countably infinite list with masks fixed before varying the parameter. -/
theorem label_holomorphic (ho : IsOpen U) {a : ι → ℂ → E}
    (hd : ∀ i, DifferentiableOn ℂ (a i) U)
    {M : ℝ} (hb : ∀ z ∈ U, Budget (fun i => a i z) M) :
    DifferentiableOn ℂ (fun z => ∑' i, a i z) U := by
  let F (s : Finset ι) (z : ℂ) := ∑ i ∈ s, a i z
  have hF (s : Finset ι) : DifferentiableOn ℂ (F s) U :=
    DifferentiableOn.sum (fun i _ => hd i)
  have bF (s : Finset ι) (z) (hz : z ∈ U) : ‖F s z‖ ≤ M :=
    (hb z hz).subtotal s
  have lF (z) (hz : z ∈ U) :
      Tendsto (fun s => F s z) atTop (𝓝 (∑' i, a i z)) := (label_summable (hb z hz)).hasSum
  exact (bounded_lists ho hF bF lF).differentiableOn (Eventually.of_forall hF) ho

end FittedCoupling

#print axioms FittedCoupling.disk_modulus
#print axioms FittedCoupling.bounded_lists
#print axioms FittedCoupling.absolute_budget
#print axioms FittedCoupling.anchor_budget
#print axioms FittedCoupling.label_summable
#print axioms FittedCoupling.label_bound
#print axioms FittedCoupling.label_holomorphic
