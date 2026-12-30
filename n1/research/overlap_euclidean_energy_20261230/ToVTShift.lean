import ToVTInput
import ToVPEnd

/-! Translate a single family centered at zero, using a common tail. -/
noncomputable section
open Set Filter Topology MeasureTheory
open GoT GoT.Deriv
namespace OSInsertion

theorem radius_le {m n : ℕ} (e : m ≤ n) : 1 / ((n : ℝ)+1) ≤ 1 / ((m : ℝ)+1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ e)

theorem shift_support {e : ℕ → Test} (s : ShrinksTo 0 e) (x : E4) (j : ℕ) :
    tsupport (tr x (e j)) ⊆ Metric.closedBall x (1 / ((j : ℝ)+1)) := by
  intro y hy
  have a := (s j).2.2 (OddLocal.translate_support (e j) y x hy)
  simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm y x] using a

theorem shift_shrinks {e : ℕ → Test} (s : ShrinksTo 0 e) (x : E4) (N : ℕ) :
    ShrinksTo x (fun j => tr x (e (N+j))) := by
  intro j
  refine ⟨fun y => (s (N+j)).1 (y-x),?_,?_⟩
  · exact (integral_sub_right_eq_self (μ := volume) (e (N+j)) x).trans (s (N+j)).2.1
  exact (shift_support s x _).trans
    (Metric.closedBall_subset_closedBall (radius_le (Nat.le_add_left _ _)))

theorem joint_tensor {n : ℕ} (e : Test) :
    Continuous (fun xy : (Fin n → E4) × (Fin n → E4) =>
      tensor (fun i => tr (xy.1 i) e) xy.2) := by
  apply continuous_finset_prod
  intro i _
  exact Complex.continuous_re.comp (e.continuous.comp
    (((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)))

#print axioms OSInsertion.radius_le
#print axioms OSInsertion.shift_support
#print axioms OSInsertion.shift_shrinks
#print axioms OSInsertion.joint_tensor
end OSInsertion
