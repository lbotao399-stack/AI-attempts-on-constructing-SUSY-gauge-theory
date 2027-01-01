import ChargeLimit.JetTransverse

/-! Common local quadratic envelope, independent of the point on the stationary line. -/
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

omit [NormedSpace ℝ X] in
private lemma norm_cont {Y : Type} [NormedAddCommGroup Y] {g : ℝ × X → Y}
    (h : ContinuousAt g 0) : ContinuousAt (fun x => ‖g x‖) 0 := h.norm

lemma Flat.envelope (hf : Flat f) (h : ContDiffAt ℝ 2 f 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × X in 𝓝 0, |f p| ≤ C * ‖p.2‖^2 := by
  let C := ‖hessian f 0‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have hb : ‖hessian f 0‖ < C := lt_add_one _
  have ht : ContinuousAt (fun z => ‖hessian f z‖) 0 := by
    exact norm_cont (g:=hessian f) (Chart.continuous_hessian h)
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp
    ((h.eventually (by norm_num)).and (ht.eventually (gt_mem_nhds hb)))
  have hm (z : ℝ × X) (hz : ‖z‖ ≤ r) : ContDiffAt ℝ 2 f z ∧ ‖hessian f z‖ ≤ C := by
    obtain ⟨ha,hd⟩ := he (show z ∈ closedBall 0 r by rwa [mem_closedBall,dist_zero_right])
    exact ⟨ha,hd.le⟩
  refine ⟨C,hc,?_⟩
  filter_upwards [closedBall_mem_nhds (0:ℝ × X) hr,
    (continuous_fst.tendsto (0:ℝ × X)).eventually hf] with p hp ht
  rw [mem_closedBall,dist_zero_right] at hp
  have hv : ‖(p.1,(0:X))‖ ≤ r := by
    rw [Prod.norm_def] at hp ⊢
    simpa using (le_max_left _ _).trans hp
  have ha : (p.1,(0:X)) + (0,p.2) = p := by ext <;> simp
  have hh := quadratic_bound (v:=(0,p.2)) hv (by rwa [ha]) hm hc ht.1 ht.2
  simpa [ha] using hh

end ChargeLimit.ThermalJet
