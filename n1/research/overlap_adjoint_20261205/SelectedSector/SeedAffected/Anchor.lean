import SeedAffected.Coordinate

/-! Sum the six routed coordinates of an affected anchor and bound its signed Gram defect. Only the small quartic and the Gram term are charged per anchor here. -/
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

def loss (δ : ℝ) (q : C) :=
  coarseLoss X δ q + |mismatchEnergy X.eval q| + |defectEnergy X.eval q|

def rate (L : ℝ) := 2*L + 3*L^2*gramCost X R N D

def Access (q : C) (region : Finset C) : Prop :=
  ∀ i j p, via X N (q,i,j) p ≠ 0 → p ∈ region

def routed (i : CC C) :=
  read (fine X R N) (rf X) i + read (bond X R N) (rn X) i

theorem anchor (h : SeedAnnulus.Caps X L) (ht : X.t ≤ 1) (q : C)
    (access : Access X N q region) :
    loss X δ q ≤ rate X R N D L*X.t^2 +
      X.t*(∑ i, ∑ j, routed X R N (q,i,j)) := by
  have e : (∑ i, ∑ j, (price X N*incoming X (q,i,j) + shell X*rc X q)) ≤
      ∑ i, ∑ j, routed X R N (q,i,j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      coordinate X R N D (q,i,j) (access i j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
  have m : |mismatchEnergy X.eval q| ≤
      price X N*X.t*(∑ i, ∑ j, incoming X (q,i,j)) :=
    mismatchPointAbs X.eval _ (carry_price X N h) q
  have a := mul_le_mul_of_nonneg_left e h.time.le
  have c := shell_bound X (δ := δ) h ht q
  have d := defect X R N D h q
  unfold loss rate
  linarith only [a,m,c,d]

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.loss
#print axioms XuGap.SeedAffected.rate
#print axioms XuGap.SeedAffected.Access
#print axioms XuGap.SeedAffected.routed
#print axioms XuGap.SeedAffected.anchor
