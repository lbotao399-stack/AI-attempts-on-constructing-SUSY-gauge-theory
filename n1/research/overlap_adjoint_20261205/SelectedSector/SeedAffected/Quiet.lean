import SeedAffected.Split

/-! On the complementary set the local box inequality excludes the third coarse range. Apply the flat cancellation and Gram estimates to the same physical row. -/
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
open SeedBudget
variable (Af : Finset F) (Ab : Finset B) (Ac : Finset C)
    {Y : Type} [PseudoMetricSpace Y] (p : F → Y) (e : B → Y) (g : C → Y)
variable (R : Boxes X region box J) (H : Ranges X R Ac p e g r)
    (hr : 1 ≤ r) (hu : X.t ≤ u) (hs : r*u ≤ 1) (hb : box*u ≤ δ)

omit [Fintype K] [Fintype C] in
include H hr hb in
theorem small (hp : 0 ≤ u) {q : C} (hq : q ∈ other X Ac p e g r u) :
    rc X q ≤ δ := by
  classical
  obtain ⟨ha,h⟩ := Finset.mem_filter.mp hq
  have hx := H.coarse ha
  by_contra! he
  apply h
  rcases witness X R hp hb hx he with ⟨i,hi,hv⟩|⟨i,hi,hv⟩
  · exact Or.inl ⟨i,(H.boxFine q hx i hi).trans (by linarith),hv⟩
  exact Or.inr ⟨i,(H.boxNoise q hx i hi).trans (by linarith),hv⟩

def Patches [DecidableEq C] (r u L σ : ℝ) : Prop :=
  ∀ q ∈ Ac, ¬Large X p e g r u q →
    Nonempty (SeedAnnulus.Patch X.eval q L (r*u) (Real.exp (-σ*r)))

include H hr hu hs hb in
theorem quiet [DecidableEq C] (h : SeedAnnulus.Caps X L) (Q : Patches X Ac p e g r u L σ) :
    lossOwner X (other X Ac p e g r u) δ ≤
      Ac.card*(32*L^4*X.t*((r*u)^2+Real.exp (-σ*r))) := by
  classical
  have ht := h.time.le
  have hp := ht.trans hu
  have fit := hu.trans (le_mul_of_one_le_left hp hr)
  refine le_trans (Finset.sum_le_sum (s := other X Ac p e g r u)
    (g := fun _ => 32*L^4*X.t*((r*u)^2+Real.exp (-σ*r))) ?_) ?_
  · intro q hq
    obtain ⟨ha,hn⟩ := Finset.mem_filter.mp hq
    exact SeedAnnulus.good_loss X h q (small X Ac p e g R H hr hb hp hq)
      fit hs (Real.exp_pos _).le (Q q ha hn).some
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card (other_sub X Ac p e g))) (by positivity)

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.small
#print axioms XuGap.SeedAffected.Patches
#print axioms XuGap.SeedAffected.quiet
