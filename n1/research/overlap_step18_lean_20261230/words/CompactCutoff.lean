import SchwartzTensor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Actual support-preserving compact cutoffs for physical half words.
This file proves eventual equality on every fixed point and bounded set, NOT
Schwartz-topology convergence. A distribution cannot yet be passed through this
sequence using these statements alone; the weighted derivative tail estimate
remains to be supplied. -/
open scoped SchwartzMap Topology ContDiff
open Filter
namespace Step18.Canonical
noncomputable section

def growingBump (k n : ℕ) : ContDiffBump (0 : Configuration k) where
  rIn := (n:ℝ)+1
  rOut := 2*((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by have := (Nat.cast_nonneg n : (0:ℝ)≤n); linarith

/-- Genuine smooth compact localization, not a cutoff assumption. -/
def compactCutoff {k : ℕ} (n : ℕ) (f : JointTest k) : JointTest k :=
  (((growingBump k n).hasCompactSupport.comp_left (g:=fun r : ℝ => (r:ℂ)) (by simp)).mul_right
    (f':=f)).toSchwartzMap
      (by exact ((Complex.ofRealCLM.contDiff).comp (growingBump k n).contDiff).mul (f.smooth ⊤))

@[simp] theorem compactCutoff_apply {k : ℕ} (n : ℕ) (f : JointTest k) (x : Configuration k) :
    compactCutoff n f x = (growingBump k n x : ℂ) * f x := rfl

theorem compactCutoff_hasCompactSupport {k : ℕ} (n : ℕ) (f : JointTest k) :
    HasCompactSupport (compactCutoff n f) :=
  ((growingBump k n).hasCompactSupport.comp_left (g:=fun r : ℝ => (r:ℂ)) (by simp)).mul_right

theorem compactCutoff_support_subset {k : ℕ} (n : ℕ) (f : JointTest k) :
    tsupport (compactCutoff n f) ⊆ tsupport f :=
  tsupport_mul_subset_right

theorem compactCutoff_one_on_ball {k : ℕ} (n : ℕ) (f : JointTest k) (x : Configuration k)
    (hx : ‖x‖ ≤ (n:ℝ)+1) : compactCutoff n f x = f x := by
  have hb : growingBump k n x = 1 := (growingBump k n).one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, dist_zero_right, growingBump] using hx)
  simp [hb]

/-- Uniform eventual equality on any bounded configuration set. -/
theorem compactCutoff_eventually_on_ball {k : ℕ} (f : JointTest k) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Configuration k, ‖x‖ ≤ B → compactCutoff n f x = f x := by
  obtain ⟨N,hN⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  apply compactCutoff_one_on_ball
  have hcast : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith

theorem compactCutoff_eventually_pointwise {k : ℕ} (f : JointTest k) (x : Configuration k) :
    ∀ᶠ n : ℕ in atTop, compactCutoff n f x = f x := by
  filter_upwards [compactCutoff_eventually_on_ball f ‖x‖] with n hn
  exact hn x le_rfl

/-- Every cutoff remains in exactly the same strict half, including all contacts. -/
def HalfWord.compactCutoff {axis : Fin 4} {u : ℝ} (w : HalfWord axis u) (n : ℕ) :
    CompactHalfWord axis u :=
  ⟨⟨⟨w.val.length,w.val.labels,Step18.Canonical.compactCutoff n w.val.test⟩,
      fun x hx j => w.property x (compactCutoff_support_subset n _ hx) j⟩,
    compactCutoff_hasCompactSupport n _⟩

#print axioms compactCutoff_hasCompactSupport
#print axioms compactCutoff_support_subset
#print axioms compactCutoff_eventually_on_ball
#print axioms compactCutoff_eventually_pointwise
end
end Step18.Canonical
