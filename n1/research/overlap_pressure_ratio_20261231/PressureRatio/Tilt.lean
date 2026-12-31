import VacuumShare.Choice

/-! Change the magnetic weight by a real number fixed before taking the cutoff limit. The bare logarithmic derivative is unchanged even at zeros. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

def tilt (X : Model) (u : ℕ → ℝ) : Model :=
  { X with
    FP := fun i N z => (u i : ℂ) * X.FP i N z
    q := fun i N y => u i * X.q i N y }

def fixed (X : Model) (t : ℝ) : Model := tilt X (fun _ => t)

def panel (X : Model) (u : ℕ → ℝ) : Model := sharePair (tilt X u)

def row (X : Model) (t : ℝ) : Model := sharePair (fixed X t)

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem tilt_log {f : ℝ → ℝ} (ht : 0 < t) (h : DifferentiableAt ℝ f x) :
    logDeriv (fun y => t * f y) x = logDeriv f x := by
  rw [logDeriv, logDeriv, Pi.div_apply, Pi.div_apply, (h.hasDerivAt.const_mul t).deriv]
  exact mul_div_mul_left _ _ ht.ne'

theorem tilt_energy (g : Frame X) (p : 0 < u i) (N : ℕ) (hx : x ∈ Ioo X.lo X.hi) :
    (tilt X u).en i N x = X.en i N x := by
  unfold Model.en
  rw [show logDeriv ((tilt X u).q i N) ((tilt X u).b i N x).re =
    logDeriv (X.q i N) (X.b i N x).re from tilt_log p (g.smooth i N _ hx)]
  rfl

theorem untilt (g : Frame X) (p : 0 < u i) (hx : x ∈ Ioo X.lo X.hi)
    (s : (tilt X u).At x i c H r e) : X.At x i c H (r/u i) e := by
  refine ⟨div_pos s.pos p,s.vacuum,(s.ratio.div_const (u i)).congr ?_,s.energy.congr ?_⟩
  · intro j
    exact mul_div_cancel_left₀ (X.rat i (c j) x) p.ne'
  · intro j
    exact tilt_energy g p _ hx

end PressureRatio

#print axioms PressureRatio.tilt_log
#print axioms PressureRatio.tilt_energy
#print axioms PressureRatio.untilt
