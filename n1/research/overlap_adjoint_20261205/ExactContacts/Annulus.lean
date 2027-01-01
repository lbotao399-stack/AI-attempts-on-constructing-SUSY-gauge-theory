import Mathlib.Analysis.Complex.AbsMax

/-!
# An annular maximum principle for transfer to a real interval
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

def ringSet := {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 6}

theorem ring_closed : IsClosed ringSet :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem ring_bounded : Bornology.IsBounded ringSet :=
  (isBounded_closedBall (x:=(0:ℂ)) (r:=6)).subset fun z h => by
    simpa only [mem_closedBall,dist_zero_right] using h.2

theorem ring_frontier {w : ℂ} (h : w ∈ frontier ringSet) : ‖w‖ = 1 ∨ ‖w‖ = 6 := by
  have a : w ∈ ringSet := ring_closed.closure_eq ▸ frontier_subset_closure h
  by_contra! e
  have b : IsOpen {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 6} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have m := interior_maximal (s:=ringSet) (t:={z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 6}) (fun _ p =>
    And.intro p.1.le p.2.le) b
  exact h.2 (m ⟨lt_of_le_of_ne a.1 (Ne.symm e.1), lt_of_le_of_ne a.2 e.2⟩)

def parameter (w : ℂ) := (10 - 3 * (w + w⁻¹)) / 16

theorem parameter_zero : parameter 3 = 0 := by norm_num [parameter]

theorem parameter_range {w : ℂ} (h : ‖w‖ = 1) :
    ∃ t ∈ Icc (1/4:ℝ) 1, parameter w = t := by
  have p := Complex.abs_re_le_norm w
  rw [h,abs_le] at p
  refine ⟨(10-6*w.re)/16,⟨by linarith,by linarith⟩,?_⟩
  rw [parameter,Complex.inv_eq_conj h,Complex.add_conj]
  push_cast
  ring

theorem parameter_bound {w : ℂ} (h : w ∈ ringSet) : ‖parameter w‖ < 2 := by
  have s := norm_add_le w w⁻¹
  rw [norm_inv] at s
  have e : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.1
  have u := norm_sub_le (10:ℂ) (3*(w+w⁻¹))
  rw [parameter,norm_div]
  rw [norm_mul] at u
  norm_num at u ⊢
  linarith [h.2]

end ExactContacts.Radial
