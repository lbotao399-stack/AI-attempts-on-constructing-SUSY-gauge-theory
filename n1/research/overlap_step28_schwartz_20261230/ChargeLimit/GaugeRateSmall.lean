import ChargeLimit.GaugeRateBottom

/-! A cutoff-only action threshold for positivity of every plaquette factor, in every volume. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {a b : ℝ}

theorem window (hc : IsCutoff c) :
    ∃ δ > (0:ℝ), ∀ g : SU2, Force.energy g < δ → 0 < c g := by
  obtain ⟨K⟩ := Force.collar hc
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    (K.smooth.continuous.continuousAt.eventually (lt_mem_nhds (Tree.top K)))
  refine ⟨ε/2,half_pos hε,fun g hg => ?_⟩
  rw [K.eq]
  apply h
  rw [Real.dist_eq,abs_lt]
  unfold Force.energy at hg
  constructor <;> linarith [le_of_abs_le (Force.tr_bound g)]

lemma face_le (U : GaugeField (N*2)) (p : Force.Face N) (hp : p ∈ Force.faces N) :
    Force.energy (Force.loop p U) ≤ Force.action U := by
  apply Finset.single_le_sum _ hp
  intro p _
  nlinarith [Force.energy_eq (Force.loop p U),sq_nonneg (Force.chord (Force.loop p U))]

theorem threshold (hc : IsCutoff c) :
    ∃ δ > (0:ℝ), ∀ (N : ℕ+) (U : GaugeField (N*2)), Tree.wilson U < δ →
      ∀ β : ℝ, 0 < wilsonWeight β c U := by
  obtain ⟨ε,hε,h⟩ := window hc
  refine ⟨4*ε,by positivity,fun N U hu β => ?_⟩
  rw [weight_eq β hc]
  rw [Tree.wilson] at hu
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun p hp => h _ ?_)
  exact (face_le _ p hp).trans_lt (by linarith)

theorem valid (hc : IsCutoff c) :
    ∃ δ > (0:ℝ), ∀ (N : ℕ+) (V : GaugeField N), Optimum.minimum V < δ →
      Available c V ∧ bottom c V = Optimum.minimum V / 4 ∧
      ∀ U, Optimum.Minimizes V U → ∀ β : ℝ, 0 < wilsonWeight β c U := by
  obtain ⟨δ,hδ,h⟩ := threshold hc
  refine ⟨δ,hδ,fun N V hm => ?_⟩
  have hp (U) (hu : Optimum.Minimizes V U) := h N U (hu.value.trans_lt hm)
  have he := (Optimum.minimize V).choose_spec
  exact ⟨⟨_,read_positive hc he.1 (hp _ he 0)⟩,attained hc he (hp _ he 0),hp⟩

theorem near_one (hc : IsCutoff c) (N : ℕ+) :
    ∀ᶠ V : GaugeField N in 𝓝 1, Available c V ∧ bottom c V = Optimum.minimum V / 4 := by
  obtain ⟨δ,hδ,h⟩ := valid hc
  have he : Continuous (fun V : GaugeField N => Tree.wilson (fill V 1)) :=
    Optimum.continuous_wilson.comp ((TreeHaar.fill_cont N).comp
      (continuous_id.prodMk continuous_const))
  have h1 : Tree.wilson (fill (1 : GaugeField N) 1) < δ := by rwa [unit,Optimum.cold]
  filter_upwards [he.continuousAt.eventually (gt_mem_nhds h1)] with V hv
  have hw := h N V (((Optimum.minimize V).choose_spec.2 _ (TreeHaar.product V 1)).trans_lt hv)
  exact ⟨hw.1,hw.2.1⟩

end ChargeLimit.Laplace
