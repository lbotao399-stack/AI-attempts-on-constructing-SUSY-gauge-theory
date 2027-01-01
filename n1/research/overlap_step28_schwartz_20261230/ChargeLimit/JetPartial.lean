import ChargeLimit.GaussLoops

/-! Time derivatives of a smooth two-variable family agree with iterated partial differentiation. -/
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

def dot (f : ℝ × X → ℝ) (p : ℝ × X) := fderiv ℝ f p (1,0)

def jet (f : ℝ × X → ℝ) (n : ℕ) (p : ℝ × X) :=
  iteratedDeriv n (fun t => f (t,p.2)) p.1

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma jet_zero (f : ℝ × X → ℝ) : jet f 0 = f := by
  funext p
  simp [jet]

lemma dot_smooth (h : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (dot f) p :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

lemma curve {t : ℝ} (x : X) : HasDerivAt (fun s => (s,x)) (1,(0:X)) t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)

lemma time (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (t,p.2)) (dot f p) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt _ (curve p.2)

lemma successor (h : DifferentiableAt ℝ (jet f n) p) :
    jet f (n+1) p = dot (jet f n) p := by
  rw [jet,iteratedDeriv_succ]
  exact (time h).deriv

lemma jet_smooth (h : ContDiffAt ℝ ∞ f p) (n : ℕ) : ContDiffAt ℝ ∞ (jet f n) p := by
  induction n generalizing p with
  | zero => simpa only [jet_zero] using h
  | succ n ih =>
    apply (dot_smooth (ih h)).congr_of_eventuallyEq
    have h1 : ContDiffAt ℝ 1 (jet f n) p := (ih h).of_le (by simp)
    filter_upwards [h1.eventually (by norm_num)] with q hq
    exact successor (hq.differentiableAt one_ne_zero)

end ChargeLimit.ThermalJet
