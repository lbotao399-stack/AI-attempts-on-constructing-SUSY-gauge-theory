import SeedAffected.Affected

/-! Only numerical supports enter the affected estimate. Each two-step path uses two radii of at most two fifths of r in the common coarse metric. -/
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
variable (Af : Finset F) (Ab : Finset B) (Ac : Finset C)
open SeedBudget
variable {Y : Type} [PseudoMetricSpace Y] (p : F → Y) (e : B → Y) (g : C → Y)

structure Ranges (r : ℝ) : Prop where
  coarse : Ac ⊆ region
  fromFine : ∀ i : CC C, i.1 ∈ Ac → ∀ j : FC F, X.M (.inl j) i ≠ 0 →
    dist (g i.1) (p j.1) ≤ 2*r/5
  fromNoise : ∀ i : CC C, i.1 ∈ Ac → ∀ j : BC B, X.M (.inr j) i ≠ 0 →
    dist (g i.1) (e j.1) ≤ 2*r/5
  transport : ∀ i j, X.ell i j ≠ 0 → dist (p i.1) (p j.1) ≤ 2*r/5
  output : ∀ i, i.1 ∈ Ac → ∀ j, X.ellc i j ≠ 0 →
    j.1 ∈ region ∧ dist (g i.1) (g j.1) ≤ 2*r/5
  boxFine : ∀ q ∈ region, ∀ i, R.fine q i ≠ 0 → dist (g q) (p i) ≤ 2*r/5
  boxNoise : ∀ q ∈ region, ∀ i, R.noise q i ≠ 0 → dist (g q) (e i) ≤ 2*r/5

structure Holds (r W : ℝ) : Prop where
  fine : ∀ q ∈ Ac, ∀ i, dist (g q) (p i) ≤ 4*r/5 → X.t < rf X i → i ∈ Af
  noise : ∀ q ∈ Ac, ∀ i, dist (g q) (e i) ≤ 4*r/5 → 2*(W*X.t) < rn X i → i ∈ Ab

variable (H : Ranges X R Ac p e g r) (hr : 0 ≤ r)

omit [DecidableEq F] [DecidableEq B] [Fintype K] in
include H hr in
theorem reached (i : CC C) (hi : i.1 ∈ Ac) (j : C) (hj : via X N i j ≠ 0) :
    j ∈ region ∧ dist (g i.1) (g j) ≤ 2*r/5 := by
  by_cases z : i.1 = j
  · rw [← z,dist_self]
    exact ⟨H.coarse hi,by positivity⟩
  have w : faces X.ellc X.cdc i j ≠ 0 := by
    intro h
    simp [via,direct,z,h] at hj
  obtain ⟨k,hk⟩ := (face_path _ w).resolve_left z
  exact H.output (i.1,i.2.2) hi (j,k) hk

omit [DecidableEq F] [DecidableEq B] [DecidableEq C] [Fintype C] [Fintype K] in
include H hr in
theorem contains (keep : Holds X Af Ab Ac p e g r W) (hf : X.t ≤ u)
    (hn : 2*(W*X.t) ≤ u) : Contains X Af Ab Ac R u := by
  refine ⟨H.coarse,?_,?_⟩
  · intro q hq i hi h
    exact keep.fine q hq i ((H.boxFine q (H.coarse hq) i hi).trans
      (by linarith)) (hf.trans_lt h)
  intro q hq i hi h
  exact keep.noise q hq i ((H.boxNoise q (H.coarse hq) i hi).trans
    (by linarith)) (hn.trans_lt h)

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.Ranges
#print axioms XuGap.SeedAffected.Holds
#print axioms XuGap.SeedAffected.reached
#print axioms XuGap.SeedAffected.contains
