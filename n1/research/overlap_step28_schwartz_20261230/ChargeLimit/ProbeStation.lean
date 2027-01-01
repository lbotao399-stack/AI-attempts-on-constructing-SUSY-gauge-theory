import ChargeLimit.ProbeArcs

/-! The whole linear subtraction is zero at a centred field, even for displacements outside a chart. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}


open Thermal.Model (energy)

def Centered (X : Chart.Field N) := ∀ Y, shifted X 1 ≤ shifted X Y

lemma centered (hc : field X = fill V (Fluctuation.center V)) : Centered X := by
  intro Y
  rw [FreeHessian.shift_eq hc, Fluctuation.origin, Fluctuation.energy, Laplace.action]
  have he := (Optimum.minimize V).choose_spec.2 _ (TreeHaar.product V (Fluctuation.center V * Y))
  unfold Optimum.minimum
  unfold Tree.wilson at he ⊢
  linarith

lemma stationary (hc : Centered X) (Y : Links (Free N)) :
    HasDerivAt (fun t => energy (linear X Y t)) 0 0 := by
  have h (Z : Thermal.Model.Fields N) :=
    ((Thermal.Model.energy_smooth N).differentiable (by norm_num) Z).hasFDerivAt
  have hp := (h _).comp_hasDerivAt 0 (physical_deriv X Y)
  have hm : IsLocalMin (energy ∘ physical X Y) 0 := by
    apply IsMinOn.isLocalMin (s:=univ) _ (univ_mem)
    intro t _
    change shifted X (motion Y 0) ≤ shifted X (motion Y t)
    rw [motion_zero]
    exact hc _
  have hl := (h _).comp_hasDerivAt 0 (linear_deriv X Y)
  rw [same,hm.hasDerivAt_eq_zero hp] at hl
  exact hl

def gradient (p : Face N) (X : Chart.Field N) (Y : Links (Free N)) :=
  fderiv ℝ term (readL p X,0) (0,stamp p Y)

lemma term_deriv (p : Face N) (X : Chart.Field N) (Y : Links (Free N)) :
    HasDerivAt (fun t : ℝ => term (readL p X,t • stamp p Y)) (gradient p X Y) 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • stamp p Y) (stamp p Y) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (stamp p Y)
  have ht := (hasDerivAt_const (0:ℝ) (readL p X)).prodMk hd
  have he := (D term_smooth _).comp_hasDerivAt 0 ht
  rw [zero_smul] at he
  exact he

theorem zero_sum (hc : Centered X) (Y : Links (Free N)) :
    ∑ p ∈ faces N, gradient p X Y = 0 := by
  have h := HasDerivAt.fun_sum (u:=faces N) (fun p _ => term_deriv p X Y)
  exact h.unique (stationary hc Y)

def phase (Y : Links (Free N)) (X : Chart.Field N) :=
  ∑ p ∈ faces N, residual term (readL p X,stamp p Y)

theorem phase_eq (hc : Centered X) (Y : Links (Free N)) :
    phase Y X = shifted X Y - shifted X 1 := by
  have hz := zero_sum hc Y
  unfold gradient at hz
  simp only [phase,residual,Finset.sum_sub_distrib,actual,base,hz,sub_zero]

end ChargeLimit.Laplace.Probe
