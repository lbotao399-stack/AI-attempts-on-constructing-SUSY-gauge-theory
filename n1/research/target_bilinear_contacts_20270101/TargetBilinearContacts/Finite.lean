import TargetBilinearContacts.Cell

/-! A single finite integer box controls every translated bump throughout a neighborhood. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology
noncomputable section
variable {d : ℝ}
def window (hd : 0 < d) : ContDiffBump (0 : Space) where
  rIn := 2*d
  rOut := 3*d
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem box (hd : 0 < d) (x : Space) :
    ∃ S : Finset Cell, ∀ y : Space, dist y x < 1 → ∀ m ∉ S, (window hd) (y + move d m) = 0 := by
  let D := (3*d+1+‖x‖)/d
  let K := ⌈D⌉
  refine ⟨Finset.Icc (fun _ => -K) (fun _ => K),?_⟩
  intro y hy m hm
  apply (window hd).zero_of_le_dist
  rw [dist_zero_right]
  change 3*d ≤ _
  by_contra! h
  apply hm
  have ky : ‖y‖ ≤ 1 + ‖x‖ := by
    rw [← dist_zero_right]
    exact (dist_triangle y x 0).trans (add_le_add hy.le (dist_zero_right _).le)
  have b := norm_sub_le (y + move d m) y
  rw [add_sub_cancel_left] at b
  have u (i : Fin 4) : -K ≤ m i ∧ m i ≤ K := by
    have g := PiLp.norm_apply_le (move d m) i
    rw [move_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hd] at g
    have z : |(m i : ℝ)| ≤ (K : ℝ) := by
      refine le_trans ?_ (Int.le_ceil D)
      apply (le_div_iff₀ hd).2
      linarith
    exact_mod_cast abs_le.mp z
  exact Finset.mem_Icc.mpr ⟨fun i => (u i).1, fun i => (u i).2⟩

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.window
#print axioms TargetBilinearContacts.box
