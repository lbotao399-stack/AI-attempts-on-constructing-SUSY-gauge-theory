import SeedAffected.Ranges

/-! Any nonzero coefficient in a routed row supplies an actual path or comparison witness. The two-step metric estimate assigns both sorts of large reads. -/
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
variable (H : Ranges X R Ac p e g r) (hr : 0 ≤ r)

theorem two {Y : Type} [PseudoMetricSpace Y] {x y z : Y}
    (h : dist x y ≤ 2*r/5) (g : dist y z ≤ 2*r/5) : dist x z ≤ 4*r/5 :=
  (dist_triangle _ y _).trans ((add_le_add h g).trans_eq (by ring))

omit [Fintype K] [DecidableEq B] in
include H hr in
theorem fine_reach (i : CC C) (hi : i.1 ∈ Ac) (j : F) (hj : fine X R N i j ≠ 0) :
    dist (g i.1) (p j) ≤ 4*r/5 := by
  by_cases z : chain (fromFine X) (faces X.ell X.cd) i j = 0
  · rw [fine,z,mul_zero,zero_add] at hj
    obtain ⟨k,hk,hf⟩ := exists_path hj
    obtain ⟨h,hd⟩ := reached X R N Ac p e g H hr i hi k hk
    rw [restrict,if_pos h] at hf
    exact two hd (H.boxFine k h j hf)
  obtain ⟨k,hk,hf⟩ := exists_path z
  have h := H.fromFine i hi k (abs_ne_zero.mp hk)
  apply two h
  rcases face_path _ hf with a|⟨u,hu⟩
  · rw [a,dist_self]
    positivity
  exact H.transport (k.1,k.2.2) (j,u) hu

omit [Fintype K] [DecidableEq F] in
include H hr in
theorem bond_reach (i : CC C) (hi : i.1 ∈ Ac) (j : B) (hj : bond X R N i j ≠ 0) :
    dist (g i.1) (e j) ≤ 4*r/5 := by
  by_cases z : chain (fromNoise X) (direct (Real.sqrt X.κ)) i j = 0
  · rw [bond,z,mul_zero,zero_add] at hj
    obtain ⟨k,hk,hn⟩ := exists_path hj
    obtain ⟨h,hd⟩ := reached X R N Ac p e g H hr i hi k hk
    rw [restrict,if_pos h] at hn
    exact two hd (H.boxNoise k h j hn)
  obtain ⟨k,hk,hn⟩ := exists_path z
  have h := H.fromNoise i hi k (abs_ne_zero.mp hk)
  have a : k.1 = j := by by_contra z; simp [direct,z] at hn
  rw [← a]
  linarith only [h,hr]

omit [Fintype K] in
include H hr in
theorem covered (keep : Holds X Af Ab Ac p e g r W) {T : Finset C} (sub : T ⊆ Ac) :
    Covered X R N Af Ab T := by
  refine ⟨?_,?_,?_⟩
  · intro q hq i j k hk
    exact (reached X R N Ac p e g H hr (q,i,j) (sub hq) k hk).1
  · intro i hi j hj h
    have hq := sub (Finset.mem_product.mp hi).1
    exact keep.fine i.1 hq j (fine_reach X R N Ac p e g H hr i hq j hj) h
  intro i hi j hj h
  have hq := sub (Finset.mem_product.mp hi).1
  exact keep.noise i.1 hq j (bond_reach X R N Ac p e g H hr i hq j hj) h

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.two
#print axioms XuGap.SeedAffected.fine_reach
#print axioms XuGap.SeedAffected.bond_reach
#print axioms XuGap.SeedAffected.covered
