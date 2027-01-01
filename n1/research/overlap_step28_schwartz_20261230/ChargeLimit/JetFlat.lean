import ChargeLimit.JetPartial

/-! Time differentiation preserves vanishing value and full gradient along the stationary line. -/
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

def Flat (f : ℝ × X → ℝ) :=
  ∀ᶠ t : ℝ in 𝓝 0, f (t,0) = 0 ∧ fderiv ℝ f (t,0) = 0

lemma dot_derivative (h : ContDiffAt ℝ 2 f p) (u : ℝ × X) :
    fderiv ℝ (dot f) p u = hessian f p (1,0) u := by
  have h1 : ContDiffAt ℝ 1 (dot f) p :=
    (Chart.one h).clm_apply contDiffAt_const
  rw [← Chart.start p u] at h1
  have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
    (show HasDerivAt (line p u) u 0 from Chart.deriv_line p u 0)
  have h3 := second (x:=p) (u:=u) (t:=0) (f:=f) (by rwa [Chart.start]) (1,0)
  rw [Chart.start] at h2 h3
  exact h2.unique h3 |>.trans (h.isSymmSndFDerivAt (by norm_num) _ _)

lemma Flat.next (hf : Flat f) (h : ContDiffAt ℝ 2 f 0) : Flat (dot f) := by
  have h0 : Tendsto (fun s : ℝ => (s,(0:X))) (𝓝 0) (𝓝 0) := (curve 0).continuousAt
  filter_upwards [hf.eventually_nhds,h0.eventually (h.eventually (by norm_num))] with t ht hs
  have h1 : HasDerivAt (fun s => fderiv ℝ f (s,0)) (hessian f (t,0) (1,0)) t :=
    ((Chart.one hs).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ (curve 0)
  have h2 : HasDerivAt (fun s => fderiv ℝ f (s,0)) 0 t :=
    (hasDerivAt_const t (0 : (ℝ × X) →L[ℝ] ℝ)).congr_of_eventuallyEq (ht.mono fun _ he => he.2)
  constructor
  · rw [dot,ht.self_of_nhds.2]
    rfl
  apply ContinuousLinearMap.ext
  intro u
  rw [dot_derivative hs,h1.unique h2]

end ChargeLimit.ThermalJet
