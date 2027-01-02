import SeedAnnulus.Selectors

/-! Bound the true shifted scalar from the retained nonlinear fine rows, noise partition and actual pull. No uniform vector bound on arbitrary input fields is used. -/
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
open SeedBudget
variable {Y : Type} (fine : F → Y) (noise : B → Y) (own : Y → Bool)
    {W : ℝ} (h : Caps X L)

structure Sizes (W L : ℝ) : Prop where
  direct : Real.sqrt X.cd ≤ L
  noise : Real.sqrt X.κ * (2*W) ≤ L
  second : ∀ p : F, ∀ a : Fin 3,
    ∑ q : F × Fin 3, |X.ell (p,a) q| * Real.exp (X.df p q.1/X.rsel) ≤ L
  M : ∀ i : InputRow F B, ∑ q, |X.M i q| ≤ L

variable (s : Sizes X W L)

omit [Fintype B] [Fintype K] [DecidableEq C] in
include h s in
theorem amplitude (p : F) (hp : chord (X.fineGroup p) ≤ X.t) (hm : X.eval.mask p = true)
    (i : Fin 2) (a : Fin 3) : |X.eval.fine (p,i,a)| ≤ L*X.t := by
  fin_cases i
  · change |Real.sqrt X.cd * curvature (X.fineGroup p) a| ≤ L*X.t
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul s.direct ((curvatureAbs _ _).trans hp) (abs_nonneg _) (zero_le_one.trans h.size)
  have e := retainedCurvatureRow X.t X.rsel L h.time.le X.fineGroup X.df X.ell p a hm (s.second p a)
  rw [mul_comm L]
  exact e

omit [Fintype K] [DecidableEq C] in
include h s in
theorem true_shift
    (hf : ∀ p ∈ rawOwned own fine, chord (X.fineGroup p) ≤ X.t ∧ X.eval.mask p = true)
    (hb : ∀ b ∈ rawOwned own noise, chord (X.noiseGroup b) ≤ 2*(W*X.t))
    (i : InputRow F B) (hi : i ∈ rawOwned own (parent fine noise)) :
    |shift X.eval i| ≤ 2*L^2*X.t := by
  have hl := zero_le_one.trans h.size
  have ht := h.time.le
  have he : |eAll X.eval i| ≤ L*X.t := by
    rcases i with ⟨p,j,a⟩ | ⟨b,a⟩
    · have hp : p ∈ rawOwned own fine :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      exact amplitude X h s p (hf p hp).1 (hf p hp).2 j a
    have hp : b ∈ rawOwned own noise :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    change |Real.sqrt X.κ * curvature (X.noiseGroup b) a| ≤ _
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((curvatureAbs _ _).trans (hb b hp))
      (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc (2:ℝ) W X.t,← mul_assoc]
    exact mul_le_mul_of_nonneg_right s.noise ht
  have hm : |pull X.eval i| ≤ L*(L*X.t) :=
    row_action (a := X.M i) (s.M i) (by positivity) (fun j _ => carry_bound X h j)
  exact (abs_sub _ _).trans ((add_le_add he hm).trans (by
    linarith only [mul_le_mul_of_nonneg_right h.size (show 0 ≤ L*X.t by positivity)]))

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Sizes
#print axioms XuGap.SeedAnnulus.amplitude
#print axioms XuGap.SeedAnnulus.true_shift
