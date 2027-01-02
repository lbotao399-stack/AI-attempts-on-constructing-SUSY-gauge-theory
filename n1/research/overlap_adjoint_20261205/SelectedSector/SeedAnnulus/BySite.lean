import SeedAnnulus.Squares

/-! Sum all scalar rows with the original parent anchor. Every omitted affine occurrence leaves its nonnegative physical square available. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851
  ActualPhysicalRowPointwisePrice851 ActualPhysicalRowsBuild851
  ActualNativeCurvatureChord851 ActualOwnerEnergyBinding851 ActualCompulsoryOwnerFinal851
open scoped Matrix
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    (D : Rows F B C K)

variable {Y : Type} (own : Y → Bool) (fine : F → Y) (noise : B → Y)

def parent : InputRow F B → Y
  | .inl p => fine p.1
  | .inr b => noise b.1

omit [Fintype K] [DecidableEq C] in
theorem group :
    (∑ i ∈ rawOwned own (parent fine noise), (shift D i)^2/2) =
    (∑ p ∈ rawOwned own fine, ∑ i : Fin 2, ∑ a : Fin 3, (shift D (.inl (p,i,a)))^2/2) +
    (∑ b ∈ rawOwned own noise, ∑ a : Fin 3, (shift D (.inr (b,a)))^2/2) := by
  simp only [rawOwned,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,parent,
    Finset.ite_sum_zero]

omit [Fintype K] [DecidableEq C] in
theorem inputs (hc : 0 ≤ X.cd) (hk : 0 ≤ X.κ) (ha : ∀ p ∈ rawOwned own fine,
    chord (X.fineGroup p) ≤ X.t ∧ X.eval.mask p = true) :
    (∑ i ∈ rawOwned own (parent fine noise), (shift X.eval i)^2/2) ≤
    (∑ p ∈ rawOwned own fine, fineEnergy X.eval p) +
    (∑ b ∈ rawOwned own noise, noiseEnergy X.eval b) := by
  rw [group]
  refine add_le_add (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum fun b _ => ?_)
  · rw [fine_exact X hc p (ha p hp).1 (ha p hp).2]
    exact le_add_of_nonneg_right (by positivity)
  rw [noise_exact X hk]
  exact le_add_of_nonneg_right (by positivity)

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.parent
#print axioms XuGap.SeedAnnulus.group
#print axioms XuGap.SeedAnnulus.inputs
