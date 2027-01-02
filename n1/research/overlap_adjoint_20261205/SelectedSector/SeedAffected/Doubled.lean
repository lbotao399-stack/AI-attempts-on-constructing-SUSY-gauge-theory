import SeedAffected.Anchor

/-! The exact product roster of active coarse parents and both three-color components has six entries per anchor. -/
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

def doubled := Ac ×ˢ (Finset.univ : Finset (Fin 2 × Fin 3))

omit [Fintype C] [DecidableEq C] in
theorem cardinal : ((doubled Ac).card : ℝ) = 6*Ac.card := by
  simp [doubled,Fintype.card_prod,mul_comm]

omit [Fintype C] [DecidableEq C] in
theorem summed (x : CC C → ℝ) :
    ∑ p ∈ doubled Ac, x p = ∑ q ∈ Ac, ∑ i, ∑ j, x (q,i,j) := by
  rw [doubled,Finset.sum_product]
  simp only [Fintype.sum_prod_type]

theorem anchors (h : SeedAnnulus.Caps X L) (ht : X.t ≤ 1)
    (access : ∀ q ∈ Ac, Access X N q region) :
    lossOwner X Ac δ ≤ Ac.card*(rate X R N D L*X.t^2) +
      X.t*(∑ p ∈ doubled Ac, routed X R N p) := by
  have e := Finset.sum_le_sum (s := Ac)
    (fun q hq => anchor X R N D (δ := δ) h ht q (access q hq))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← summed] at e
  exact e

def perAnchor (L : ℝ) :=
  rate X R N D L + 6*(fineRow X R N D + 2*W*bondRow X R N D)

omit [DecidableEq F] [DecidableEq B] [DecidableEq C] in
theorem perAnchor_nonneg (hw : 0 ≤ W) (hl : 0 ≤ L) :
    0 ≤ perAnchor X R N D (W := W) L := by
  classical
  have hf := (fine_bounds X R N D).pos
  have hn := (bond_bounds X R N D).pos
  have hg := gram_nonneg X R N D
  unfold perAnchor rate
  positivity

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.doubled
#print axioms XuGap.SeedAffected.cardinal
#print axioms XuGap.SeedAffected.summed
#print axioms XuGap.SeedAffected.anchors
#print axioms XuGap.SeedAffected.perAnchor
#print axioms XuGap.SeedAffected.perAnchor_nonneg
