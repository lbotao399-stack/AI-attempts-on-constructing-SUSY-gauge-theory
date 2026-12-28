import SlopePoint

/-!
# Duality between the absolute slot sum and the pointwise field bound
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule Finset
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n K : ℕ} [NeZero n] {U : Config n} {D B : ℝ} {s : Selection}

def slotSum (z : Fields n) := ∑ i, ‖flatten n z i‖

omit [NeZero n] in
theorem slotSum_nonneg (z : Fields n) : 0 ≤ slotSum z := sum_nonneg fun _ _ => norm_nonneg _

omit [NeZero n] in
theorem slot_site (z : Fields n) (i : Slot n) : ‖flatten n z i‖ ≤ ‖z i.1‖ :=
  (PiLp.norm_apply_le (z i.1 i.2.2) i.2.1).trans (PiLp.norm_apply_le (z i.1) i.2.2)

omit [NeZero n] in
theorem slot_field (z : Fields n) (i : Slot n) : ‖flatten n z i‖ ≤ ‖z‖ :=
  (slot_site z i).trans (PiLp.norm_apply_le _ _)

omit [NeZero n] in
theorem slot_bound (z u : Fields n) {M : ℝ} (b : ∀ i, ‖flatten n u i‖ ≤ M) :
    ‖⟪z,u⟫_ℂ‖ ≤ slotSum z*M := by
  rw [flatten_inner,dotProduct,slotSum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [Pi.star_apply,norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)

theorem occupied_slot (d : Band U B) (u : Fields n) {M : ℝ} (b : ∀ i, ‖flatten n u i‖ ≤ M)
    (i : Slot n) : ‖flatten n (onFields d.H u) i‖ ≤ d.A*M := by
  have p : 0 ≤ M := (norm_nonneg _).trans (b i)
  have e : (∑ j, ‖d.H i j‖) ≤ d.A := by
    refine le_trans (sum_le_sum fun j _ => ?_) (d.hHr i)
    exact le_mul_of_one_le_left (norm_nonneg _) (d.hw i j)
  rw [flatten_onFields,mulVec,dotProduct]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right e p))
  rw [sum_mul]
  exact sum_le_sum fun j _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (b j) (norm_nonneg _))

theorem unoccupied_slot (d : Band U B) (u : Fields n) {M : ℝ} (b : ∀ i, ‖flatten n u i‖ ≤ M)
    (i : Slot n) : ‖flatten n (u-onFields d.H u) i‖ ≤ (1+d.A)*M := by
  rw [map_sub,Pi.sub_apply,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b i) (occupied_slot d u b i))

theorem self_inner_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E)
    {r : ℝ} (p : 0 ≤ r) (h : ‖⟪x,x⟫_ℂ‖ ≤ r*‖x‖) : ‖x‖ ≤ r := by
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at h
  rcases (norm_nonneg x).eq_or_lt with a|a
  · exact a.symm.trans_le p
  exact le_of_mul_le_mul_right h a

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slotSum_nonneg
#print axioms XuGap.MagneticGrid.slot_site
#print axioms XuGap.MagneticGrid.slot_field
#print axioms XuGap.MagneticGrid.slot_bound
#print axioms XuGap.MagneticGrid.occupied_slot
#print axioms XuGap.MagneticGrid.unoccupied_slot
#print axioms XuGap.MagneticGrid.self_inner_test
