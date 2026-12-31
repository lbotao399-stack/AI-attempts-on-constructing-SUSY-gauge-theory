import TrialShift.Narrow

/-! Change the auxiliary analytic pair, keeping the original coupling and lattice. The real multiplier is recovered explicitly. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

def damp (q : ℝ) : ℝ := q / (1 + q)

def sharePair (X : Model) : Model :=
  { X with
    F := fun i N z => X.F i N z * (X.F i N z + X.FP i N z)
    FP := fun i N z => X.F i N z * X.FP i N z
    q := fun i N => damp ∘ X.q i N }

theorem complement {q : ℝ} (hq : 0 ≤ q) :
    1 - damp q = 1 / (1 + q) := by
  have : 0 < 1+q := by positivity
  unfold damp
  field_simp

theorem recover_ratio {q : ℝ} (hq : 0 ≤ q) :
    damp q / (1 - damp q) = q := by
  have : 0 < 1+q := by positivity
  rw [complement hq, damp]
  field_simp

theorem damp_slope {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (hp : 0 ≤ f x) :
    HasDerivAt (damp ∘ f) (deriv f x / (1 + f x)^2) x := by
  have u := hf.hasDerivAt.div (hf.hasDerivAt.const_add 1) (show 1 + f x ≠ 0 by positivity)
  simpa only [comp_def, damp, show deriv f x * (1 + f x) - f x * deriv f x = deriv f x by ring] using u

theorem damp_log {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (hp : 0 ≤ f x) :
    logDeriv (damp ∘ f) x = logDeriv f x * (1 - damp (f x)) := by
  rw [logDeriv, logDeriv, Pi.div_apply, Pi.div_apply, (damp_slope hf hp).deriv, comp_apply, complement hp, damp]
  have : 0 < 1 + f x := by positivity
  rcases hp.eq_or_lt with he|h
  · simp [← he]
  · field_simp
    ring

theorem damp_energy (X : Model) (i N : ℕ) (x : ℝ)
    (h : DifferentiableAt ℝ (X.q i N) (X.b i N x).re) (p : 0 ≤ X.rat i N x) :
    (sharePair X).en i N x = X.en i N x * (1 - (sharePair X).rat i N x) := by
  unfold Model.en Model.rat
  simp only [sharePair, damp_log h p, comp_apply]
  ring

theorem scalar_ratio {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    damp (p/a) = a*p / (a*(a+p)) ∧ 1-damp (p/a) = a/(a+p) := by
  have : 0 < a+p := by positivity
  rw [complement (div_nonneg hp ha.le), damp]
  constructor <;> field_simp
  ring

end VacuumShare

#print axioms VacuumShare.complement
#print axioms VacuumShare.recover_ratio
#print axioms VacuumShare.damp_slope
#print axioms VacuumShare.damp_log
#print axioms VacuumShare.damp_energy
#print axioms VacuumShare.scalar_ratio
