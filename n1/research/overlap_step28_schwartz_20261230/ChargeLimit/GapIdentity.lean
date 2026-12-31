import ChargeLimit.JetAnalytic

/-! Analytic uniqueness along a line for an entire family of
readings. Closure is required for first derivatives only and allows
arbitrary finite linear combinations with constant coefficients. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Gaps

variable {U : Set (ℝ → ℂ)} {g : ℝ → ℂ} {x y : ℝ}

def Regular (U : Set (ℝ → ℂ)) := ∀ g ∈ U, ∀ r, AnalyticAt ℝ g r

def Closed (U : Set (ℝ → ℂ)) := ∀ g ∈ U, deriv g ∈ Submodule.span ℂ U

lemma Regular.span (h : Regular U) (hg : g ∈ Submodule.span ℂ U) :
    ∀ r, AnalyticAt ℝ g r := by
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => exact fun _ => analyticAt_const
  | add _ _ _ _ hi hj => exact fun r => (hi r).add (hj r)
  | smul c _ _ hi => exact fun r => (analyticAt_const (v := c)).smul (hi r)

lemma Closed.span (h : Closed U) (a : Regular U) (hg : g ∈ Submodule.span ℂ U) :
    deriv g ∈ Submodule.span ℂ U := by
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | add f g hf hg hi hj =>
    rw [show deriv (f+g) = deriv f + deriv g from funext fun r =>
      deriv_add (a.span hf r).differentiableAt (a.span hg r).differentiableAt]
    exact Submodule.add_mem _ hi hj
  | smul c f hf hi =>
    rw [show deriv (c • f) = c • deriv f from funext fun r =>
      deriv_const_smul c (a.span hf r).differentiableAt]
    exact Submodule.smul_mem _ c hi

lemma Closed.iterate (h : Closed U) (a : Regular U) (hg : g ∈ U) (n : ℕ) :
    iteratedDeriv n g ∈ Submodule.span ℂ U := by
  induction n with
  | zero => simpa using Submodule.subset_span (R := ℂ) hg
  | succ n ih => rw [iteratedDeriv_succ]; exact h.span a ih

lemma zero_span (h : ∀ g ∈ U, g x = 0) (hg : g ∈ Submodule.span ℂ U) : g x = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rfl
  | add _ _ _ _ hi hj => simp [hi,hj]
  | smul _ _ _ hi => simp [hi]

theorem propagate (h : Closed U) (a : Regular U) (hz : ∀ g ∈ U, g x = 0) :
    ∀ g ∈ U, g y = 0 :=
  fun g hg => Jets.identity (a g hg) (fun n => zero_span hz (h.iterate a hg n)) y

end ChargeLimit.Heat.Gaps
