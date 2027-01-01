import SeedAffected.Physical

/-! The actual mismatch majorant and the additional sixth share combine at each coarse coordinate. No unsigned identity is postulated. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualPhysicalRowsBuild851 ActualOwnerMismatchDefectPrice851
  ActualPhysicalCarryPrice851 ActualNativeReserveFromCarry851 SeedReserves
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d r L σ box : ℝ} {J : ℕ} {region : Finset C}
variable (R : Boxes X region box J) (N : Native X f W δ r)
variable (D : Data X R)
variable [DecidableEq F] [DecidableEq B] [DecidableEq C]

def incoming (i : CC C) :=
  (∑ p, |X.M p i| * |eAll X.eval p|) + |X.eval.coarse i|

omit [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] in
theorem split (i : CC C) : incoming X i =
    read (fromFine X) (fun p => |X.eval.fine p|) i +
      read (fromNoise X) (fun p => |X.eval.noise p|) i + |X.eval.coarse i| := by
  rw [incoming,Fintype.sum_sum_type]
  rfl

include D in
theorem coordinate (i : CC C) (access : ∀ j, via X N i j ≠ 0 → j ∈ region) :
    price X N*incoming X i + shell X*rc X i.1 ≤
      read (fine X R N) (rf X) i + read (bond X R N) (rn X) i := by
  have hf := mul_le_mul_of_nonneg_left (physical_fine X i) (price_nonneg X N)
  have hn := mul_le_mul_of_nonneg_left (physical_noise X i) (price_nonneg X N)
  have hc := (physical_coarse X N i).trans (comparison X R N D i access)
  unfold fine bond
  rw [read_add,read_add,read_scale,read_scale,split]
  linarith only [hf,hn,hc]

omit [NeZero n] [Fintype F] [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] in
theorem shell_bound (h : SeedAnnulus.Caps X L) (ht : X.t ≤ 1) (q : C) :
    coarseLoss X δ q ≤ 2*L*X.t^2 + X.t*(6*(shell X*rc X q)) := by
  have hp := h.time.le
  have hc := h.coarse
  have hl := zero_le_one.trans h.size
  have hn := shell_nonneg X
  have hr : 0 ≤ rc X q := Real.sqrt_nonneg _
  unfold coarseLoss
  split
  · next hq =>
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have e := mul_le_mul h.upper (pow_le_pow_left₀ hr (hq.trans h.fit) 4)
      (by positivity) hl
    have e' := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp ht (show 2 ≤ 4 by decide)) hl
    unfold rc at *
    linarith only [e,e']
  split
  · positivity
  have e := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right 0 X.bc)
    h.fit h.primed (le_max_left _ _)) hr
  refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ 2*L*X.t^2 by positivity))
  unfold shell rc at *
  linarith only [e]

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.incoming
#print axioms XuGap.SeedAffected.split
#print axioms XuGap.SeedAffected.coordinate
#print axioms XuGap.SeedAffected.shell_bound
