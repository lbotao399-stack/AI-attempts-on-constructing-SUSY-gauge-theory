import CaptureStep

noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000


open Finset
open scoped InnerProductSpace
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (z : ι → E)

theorem power_self (x y : E) (n : ℕ) :
    ⟪(frameStep z)^[n] x,y⟫_ℝ = ⟪x,(frameStep z)^[n] y⟫_ℝ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, step_self, Function.iterate_succ_apply']

theorem frame_pos (budget : ∑ i, ‖z i‖^2 ≤ 1) (x : E) :
    0 ≤ ⟪frameStep z x,x⟫_ℝ :=
  (sq_nonneg _).trans (frame_drop z budget x).2

theorem frame_decrease (budget : ∑ i, ‖z i‖^2 ≤ 1) (x : E) :
    ‖frameStep z x‖^2 + capturedEnergy (frameStep z) x ≤ ‖x‖^2 := by
  unfold capturedEnergy
  linarith [(frame_drop z budget x).2]

theorem step_bound (budget : ∑ i, ‖z i‖^2 ≤ 1) (x : E) (n : ℕ) :
    ‖(frameStep z)^[n+1] x‖^2 +
       ((n:ℝ)+1) * capturedEnergy (frameStep z) ((frameStep z)^[n] x) ≤ ‖x‖^2 := by
  induction n with
  | zero =>
    simpa using frame_decrease z budget x
  | succ n ih =>
    let y := (frameStep z)^[n] x
    have a := decreasing _ (step_self z) (frame_pos z budget) y
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
    rw [Function.iterate_succ_apply'] at ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Nat.cast_succ]
    change ‖frameStep z y‖^2 + _ * capturedEnergy _ y ≤ _ at ih
    change ‖frameStep z (frameStep z y)‖^2 + _ * capturedEnergy _ (frameStep z y) ≤ _
    linarith [frame_decrease z budget (frameStep z y)]

theorem remainder_diag (budget : ∑ i, ‖z i‖^2 ≤ 1) (i : ι) (n : ℕ) :
    ‖(frameStep z)^[n] (z i)‖^2 ≤ 1 / ((n:ℝ)+1) := by
  let u := (frameStep z)^[n] (z i)
  have h : ⟪z i,(frameStep z)^[n] u⟫_ℝ ^ 2 ≤
      capturedEnergy (frameStep z) ((frameStep z)^[n] u) := by
    rw [energy_eq]
    exact single_le_sum (f:=fun j => ⟪z j,(frameStep z)^[n] u⟫_ℝ^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [←power_self] at h
  change ⟪u,u⟫_ℝ ^ 2 ≤ _ at h
  rw [real_inner_self_eq_norm_sq] at h
  have a := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
  have b : ((n:ℝ)+1) * (‖u‖^2)^2 ≤ ‖u‖^2 := by
    linarith [step_bound z budget u n, sq_nonneg ‖(frameStep z)^[n+1] u‖]
  change ‖u‖^2 ≤ _
  rcases (sq_nonneg ‖u‖).eq_or_lt with h0|hp
  · rw [← h0]; positivity
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem remainder_entry (budget : ∑ i, ‖z i‖^2 ≤ 1) (i j : ι) (n : ℕ) :
    |⟪z i,(frameStep z)^[n+n] (z j)⟫_ℝ| ≤ 1 / ((n:ℝ)+1) := by
  rw [Function.iterate_add_apply, ←power_self]
  apply (abs_real_inner_le_norm _ _).trans
  nlinarith [remainder_diag z budget i n, remainder_diag z budget j n,
    sq_nonneg (‖(frameStep z)^[n] (z i)‖ - ‖(frameStep z)^[n] (z j)‖)]

theorem remainder_all (budget : ∑ i, ‖z i‖^2 ≤ 1) (x : E) (n : ℕ) :
    0 ≤ ⟪x,(frameStep z)^[n+n] x⟫_ℝ ∧ ⟪x,(frameStep z)^[n+n] x⟫_ℝ ≤ ‖x‖^2 := by
  rw [Function.iterate_add_apply, ←power_self,real_inner_self_eq_norm_sq]
  refine ⟨sq_nonneg _,?_⟩
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    linarith [frame_decrease z budget ((frameStep z)^[n] x),
      (frame_drop z budget ((frameStep z)^[n] x)).1]

#print axioms Overlap.Conditional.power_self
#print axioms Overlap.Conditional.frame_pos
#print axioms Overlap.Conditional.frame_decrease
#print axioms Overlap.Conditional.step_bound
#print axioms Overlap.Conditional.remainder_diag
#print axioms Overlap.Conditional.remainder_entry
#print axioms Overlap.Conditional.remainder_all

end Overlap.Conditional
