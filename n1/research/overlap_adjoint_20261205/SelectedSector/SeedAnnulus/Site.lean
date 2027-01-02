import SeedAnnulus.Six

/-! The chosen site loss now depends only on the two local incidence bounds and the physical constants of the patch. -/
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
open ActualPhysicalCarryPrice851 ActualNativeReserveFromCarry851
  ActualNativeOwnerRawReserve851 ActualNativeCoarseReserve851
variable {L u ε δ : ℝ}
open SeedBudget ActualOwnerMismatchDefectPrice851
variable {Y A : Type} [Fintype A] (own : Y → Bool) (fine : F → Y) (noise : B → Y)
    (coarse : C → Y) (compl : K → Y) (affine : A → Y) (selected : A → Bool) (cur : A → ℝ)
    {r w σ : ℝ} {nc na : ℕ} (h : Caps X L)

def coefficient (nc na : ℕ) (L : ℝ) := (nc:ℝ)*(32*L^4)+na*(2*(2*L^2)^2)

theorem coefficient_nn (nc na : ℕ) (L : ℝ) : 0 ≤ coefficient nc na L := by
  unfold coefficient
  positivity

theorem counted {I : Type} [Fintype I] {a : I → Y} {k : ℕ}
    (hs : slots Finset.univ (fun i => {a i}) k) (x : Y) :
    (rawOwned (atSite x) a).card ≤ k := by
  classical
  simpa only [rawOwned,atSite,decide_eq_true_eq,Finset.mem_singleton] using hs x

theorem marked {affine : A → Y} (hs : slots Finset.univ (fun i => {affine i}) na) (x : Y) :
    (selectedAt (atSite x) affine selected).card ≤ na := by
  refine (Finset.card_le_card ?_).trans (counted hs x)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩

theorem charges (hr : 1 ≤ r) {t : ℝ} (ht : 0 ≤ t) (σ L : ℝ) {c a : ℕ}
    (hc : c ≤ nc) (ha : a ≤ na) :
    (c:ℝ)*(32*L^4*t*((r*t)^2+Real.exp (-σ*r))) + a*(2*(2*L^2)^2*t^3) ≤
      loss (coefficient nc na L) r σ t := by
  have e : 1 ≤ r^2 := one_le_pow₀ hr
  have h₁ : t*((r*t)^2+Real.exp (-σ*r)) ≤ r^2*(t^3+t*Real.exp (-σ*r)) := by
    linarith only [mul_le_mul_of_nonneg_right e
      (show 0 ≤ t*Real.exp (-σ*r) by positivity)]
  have h₂ : t^3 ≤ r^2*(t^3+t*Real.exp (-σ*r)) :=
    (le_mul_of_one_le_left (by positivity) e).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  have a₁ := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hc)
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 32*L^4 by positivity)) (by positivity) (by positivity)
  have a₂ := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr ha)
    (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*(2*L^2)^2 by positivity)) (by positivity) (by positivity)
  unfold loss coefficient
  linarith only [a₁,a₂]

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.coefficient
#print axioms XuGap.SeedAnnulus.coefficient_nn
#print axioms XuGap.SeedAnnulus.counted
#print axioms XuGap.SeedAnnulus.marked
#print axioms XuGap.SeedAnnulus.charges
