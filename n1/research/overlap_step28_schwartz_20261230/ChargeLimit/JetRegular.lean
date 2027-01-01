import ChargeLimit.JetStation

/-! Smooth ambient representatives yield continuous time derivatives on the group. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

def Regular (F : ℝ × Links E → ℝ) : Prop :=
  ∃ f : ℝ × Env E → ℝ, (∀ x : Links E, ContDiffAt ℝ ∞ f (0,entry x)) ∧
    F = fun p => f (p.1,entry p.2)

lemma embed (E : Type) [Fintype E] :
    Continuous (fun z : ℝ × Links E => (z.1,entry z.2)) :=
  continuous_fst.prodMk ((Laplace.point_cont E).comp continuous_snd)

lemma Regular.at_jet (h : Regular F) (n : ℕ) (x : Links E) :
    ContinuousAt (jet F n) (0,x) := by
  obtain ⟨f,hf,rfl⟩ := h
  exact (jet_smooth (hf x) n).continuousAt.comp (f:=fun z : ℝ × Links E => (z.1,entry z.2))
    ((embed E).continuousAt (x:=((0:ℝ),x)))

lemma Regular.cont (h : Regular F) (n : ℕ) :
    Continuous (fun x => jet F n (0,x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (h.at_jet n x).comp (f:=fun z : Links E => ((0:ℝ),z))
      (continuous_const.prodMk continuous_id).continuousAt

omit [Fintype E] in
lemma uniform {P : ℝ → Links E → Prop}
    (h : ∀ x, ∀ᶠ z : ℝ × Links E in 𝓝 (0,x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, P t x := by
  have ht := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀:=(0:ℝ)) (P:=P) (fun x _ => h x)
  exact ht.mono fun _ he x => he x (mem_univ _)

lemma Regular.bound (h : Regular F) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ x, |jet F n (t,x)| ≤ M := by
  obtain ⟨C,hc⟩ := isCompact_univ.exists_bound_of_continuousOn (h.cont n).continuousOn
  refine ⟨|C|+1,by positivity,uniform fun x => ?_⟩
  have hb : |jet F n (0,x)| < |C|+1 := by
    rw [← Real.norm_eq_abs]
    exact ((hc x (mem_univ _)).trans (le_abs_self C)).trans_lt (lt_add_one _)
  exact ((h.at_jet n x).abs.eventually (gt_mem_nhds hb)).mono fun _ he => he.le

end ChargeLimit.ThermalJet
