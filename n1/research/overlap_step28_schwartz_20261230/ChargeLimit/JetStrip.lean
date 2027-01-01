import ChargeLimit.JetRegular

/-! Differentiate on a common open interval for the whole compact fiber. -/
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

lemma Regular.der (h : Regular F) (n : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x, HasDerivAt (fun s => jet F n (s,x)) (jet F (n+1) (t,x)) t := by
  obtain ⟨f,hf,rfl⟩ := h
  apply uniform
  intro x
  have h1 : ContDiffAt ℝ 1 (jet f n) (0,entry x) := (jet_smooth (hf x) n).of_le (by simp)
  filter_upwards [((embed E).tendsto ((0:ℝ),x)).eventually (h1.eventually (by norm_num))]
    with p hp
  have hd : DifferentiableAt ℝ (jet f n) (p.1,entry p.2) := hp.differentiableAt one_ne_zero
  change HasDerivAt (fun s => jet f n (s,entry p.2)) (jet f (n+1) (p.1,entry p.2)) p.1
  rw [successor hd]
  exact time hd

lemma Regular.slice (h : Regular F) :
    ∀ᶠ t : ℝ in 𝓝 0, Continuous (fun x => F (t,x)) := by
  obtain ⟨f,hf,rfl⟩ := h
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ x : Links E, ContinuousAt f (t,entry x) := by
    apply uniform
    intro x
    have h1 : ContDiffAt ℝ 1 f (0,entry x) := (hf x).of_le (by simp)
    filter_upwards [((embed E).tendsto ((0:ℝ),x)).eventually (h1.eventually (by norm_num))]
      with p hp
    exact hp.continuousAt
  filter_upwards [ht] with t he
  exact continuous_iff_continuousAt.mpr fun x =>
    (he x).comp (f:=fun y : Links E => (t,entry y))
      (continuous_const.prodMk (Laplace.point_cont E)).continuousAt

end ChargeLimit.ThermalJet
