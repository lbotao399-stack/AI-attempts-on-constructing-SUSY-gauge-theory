import TargetFree.OnlyPairs
import TargetFree.Readings

/-! Openness and subtraction at one finite index. No convergence of the scalar shifts is required. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

def close (D H : Matrix Panel Panel ℂ) (ε : ℝ) : Prop := ∀ i j, ‖D i j - H i j‖ ≤ ε

theorem room {H : Matrix Panel Panel ℂ} (h : IsUnit H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D, close D H ε → IsUnit D := by
  by_contra! hn
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose D c e using fun n => hn (r n) (by unfold r; positivity)
  have a : ∀ i j, Tendsto (fun n => D n i j) atTop (𝓝 (H i j)) := by
    intro i j
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => c n i j)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,b⟩ := (eventually_unit h a).exists
  exact e n b

def outer (a b : Panel → ℂ) : Matrix Panel Panel ℂ :=
  Matrix.of fun i j => a i * b j

theorem adjusted (P : Matrix Panel Panel ℂ) (l r a b : Panel → ℂ) :
    corrected P l r a b = cross P l r + outer (l-a) (r-b) := by
  ext i j
  simp only [corrected,cross,outer,Matrix.add_apply,of_apply,Pi.sub_apply]
  ring

theorem change_means (P : Matrix Panel Panel ℂ) (l r a b : Panel → ℂ) :
    cross P l r + outer a b = corrected P l r (l-a) (r-b) := by
  rw [adjusted,sub_sub_cancel,sub_sub_cancel]

theorem close_shift {C D H T : Matrix Panel Panel ℂ} {ε : ℝ}
    (e : close C D (ε/2)) (h : close (D + T) H (ε/2)) :
    close (C + T) H ε := by
  intro i j
  have a : (C + T) i j - H i j = (C i j - D i j) + ((D + T) i j - H i j) := by
    simp only [Matrix.add_apply]
    ring
  rw [a]
  exact (norm_add_le _ _).trans ((add_le_add (e i j) (h i j)).trans (by linarith))

end
end TargetFree

#print axioms TargetFree.close
#print axioms TargetFree.room
#print axioms TargetFree.outer
#print axioms TargetFree.adjusted
#print axioms TargetFree.change_means
#print axioms TargetFree.close_shift
