import TargetLocalWard.Pull
import TargetLocalWard.Patch

/-! The differential vanishes and the Hessian is diagonal in the Pauli directions. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
theorem neg_fixed {v : Y} (h : -v = v) : v = 0 := by
  have k : (2 : ℝ) • v = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp k).resolve_left (by norm_num)

theorem first_axis (h : PatchLaw ρ P f) (hd : DifferentiableAt ℝ (readField ρ f) 0)
    (b : Fin 3) (w : Line N) : fderiv ℝ (readField ρ f) 0 (axis b w) = 0 := by
  obtain ⟨a,ha⟩ := exists_ne b
  have p := pull_one (B:=ContinuousLinearMap.id ℝ _) hd (half_turn h a) (axis b w)
  rw [turn_axis,if_neg ha,map_neg] at p
  exact neg_fixed p

theorem first_zero (h : PatchLaw ρ P f) (hd : DifferentiableAt ℝ (readField ρ f) 0) :
    fderiv ℝ (readField ρ f) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← sum_axis x,map_sum]
  simp [first_axis h hd]

theorem off_diagonal (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    {a b : Fin 3} (hab : a ≠ b) (u v : Line N) :
    hess (readField ρ f) (axis a u) (axis b v) = 0 := by
  have p := pull_two (B:=ContinuousLinearMap.id ℝ _) hd (half_turn h a) (axis a u) (axis b v)
  rw [turn_axis,if_pos rfl,turn_axis,if_neg hab,map_neg] at p
  exact neg_fixed p

end
end TargetLocalWard

#print axioms TargetLocalWard.neg_fixed
#print axioms TargetLocalWard.first_axis
#print axioms TargetLocalWard.first_zero
#print axioms TargetLocalWard.off_diagonal
