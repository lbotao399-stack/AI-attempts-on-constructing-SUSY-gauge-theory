import SeedAnnulus.Carry

/-! Sum the actual three coarse terms and the nonnegative complement over their parent anchor set. No bound on the number of complementary coordinates is needed. -/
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

include h in
theorem rest (fit : X.t ≤ u) (hu : u ≤ 1) (he : 0 ≤ ε)
    (hc : ∀ q ∈ rawOwned own coarse, chord (X.coarseGroup q) ≤ X.tc)
    (localData : ∀ q ∈ rawOwned own coarse, Nonempty (Patch X.eval q L u ε)) :
    (∑ p ∈ rawOwned own fine, fineEnergy X.eval p) +
      (∑ b ∈ rawOwned own noise, noiseEnergy X.eval b) -
      (rawOwned own coarse).card * (32*L^4*X.t*(u^2+ε)) ≤
      rawOwnedEnergy own fine noise coarse compl X.eval := by
  have a := Finset.sum_le_sum (s := rawOwned own coarse)
    (fun q hq => good_anchor X h q (hc q hq) fit hu he (localData q hq).some)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib] at a
  have b : 0 ≤ ∑ k ∈ rawOwned own compl, complementEnergy X.eval k :=
    Finset.sum_nonneg (fun k _ => actualComplementNonnegative X.eval k)
  unfold rawOwnedEnergy
  linarith only [a,b]

include h in
theorem combined (hw : 0 ≤ w) (fit : X.t ≤ u) (hu : u ≤ 1) (he : 0 ≤ ε)
    (hf : ∀ p ∈ rawOwned own fine, chord (X.fineGroup p) ≤ X.t ∧ X.eval.mask p = true)
    (hc : ∀ q ∈ rawOwned own coarse, chord (X.coarseGroup q) ≤ X.tc)
    (localData : ∀ q ∈ rawOwned own coarse, Nonempty (Patch X.eval q L u ε))
    (M : Match X.eval own fine noise affine selected cur w (2*L^2) X.t) :
    -(w*((rawOwned own coarse).card*(32*L^4*X.t*(u^2+ε)) +
      (selectedAt own affine selected).card*(2*(2*L^2)^2*X.t^3))) ≤
      w*rawOwnedEnergy own fine noise coarse compl X.eval +
        negativeAffine own affine selected cur := by
  have hr := rest X own fine noise coarse compl h fit hu he hc localData
  have e := inputs X own fine noise h.fine h.noise hf
  have a := subtract X.eval own fine noise affine selected cur hw h.time.le
    (fit.trans hu) (by positivity) M
  linarith only [a,mul_le_mul_of_nonneg_left hr hw,mul_le_mul_of_nonneg_left e hw]

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.rest
#print axioms XuGap.SeedAnnulus.combined
