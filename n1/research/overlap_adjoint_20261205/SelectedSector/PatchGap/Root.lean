import PatchGap.Linearize

/-! The other endpoint cancels against the root row. This yields precisely the difference of the two uniform responses in (8.35), including the root response itself. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

theorem frame_tangent (r : S) (v : Pairs S × Slice S) :
    HasDerivAt (fun t : ℝ => eqn r (t • v)) (forcing r v.1 + v.2) 0 := by
  letI : Nonempty S := ⟨r⟩
  have hn : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun c => ?_
  have h := (along (v.2 r c)).fun_add ((HasDerivAt.fun_sum (u := Finset.univ)
    (fun y _ => diff_pair x y r v c)).div_const (Fintype.card S:ℝ))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    add_div,mul_div_cancel_left₀ _ hn,← add_assoc,add_comm (v.2 r c),add_assoc,
    add_sub_cancel] at h
  exact h

theorem frame_exists (r : S) :
    ∃ g : Pairs S → Slice S, ContDiff ℝ ∞ g ∧ ContDiffAt ℝ ω g 0 ∧
      (∀ᶠ x : Pairs S × Slice S in 𝓝 0, eqn r x = 0 → g x.1 = x.2) ∧
      ∀ v, HasDerivAt (fun t : ℝ => g (t • v)) (-(forcing r v)) 0 :=
  solve (analytic_eqn r) (origin_eqn r) (frame_tangent r)

def angles (r : S) := (frame_exists r).choose
theorem smooth_angles (r : S) : ContDiff ℝ ∞ (angles r) := (frame_exists r).choose_spec.1
theorem analytic_angles (r : S) : ContDiffAt ℝ ω (angles r) 0 := (frame_exists r).choose_spec.2.1
theorem recover_angles (r : S) :
    ∀ᶠ x : Pairs S × Slice S in 𝓝 0, eqn r x = 0 → angles r x.1 = x.2 :=
  (frame_exists r).choose_spec.2.2.1

theorem angles_zero (r : S) : angles r 0 = 0 :=
  (recover_angles r).self_of_nhds (origin_eqn r)

theorem angles_deriv (r : S) (M : Pairs S) :
    fderiv ℝ (angles r) 0 M = -forcing r M :=
  (read_line ((smooth_angles r).differentiable (by simp) 0) M).unique
    ((frame_exists r).choose_spec.2.2.2 M)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.frame_tangent
#print axioms XuGap.PatchGap.frame_exists
#print axioms XuGap.PatchGap.angles
#print axioms XuGap.PatchGap.smooth_angles
#print axioms XuGap.PatchGap.analytic_angles
#print axioms XuGap.PatchGap.recover_angles
#print axioms XuGap.PatchGap.angles_zero
#print axioms XuGap.PatchGap.angles_deriv
