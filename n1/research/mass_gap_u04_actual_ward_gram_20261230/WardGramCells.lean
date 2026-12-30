import XuGap.WardGramNormalize
import XuGap.WardGramIntegral

/-!
# Joint control of every physical linear row word in the original law

All counts and lengths use the same spacing. Each array may read all the
links. The moment hypothesis is independent of the array and its length.
-/

noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {n k : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) {a : ℝ} (r : ℕ)

theorem many_rows (e : Even n) (hm : 0 ≤ m) (hp : 0 < p)
    (ha : 0 < a) (hr : 0 < r) {C : ℝ} (hc : 0 ≤ C) (cells : ℕ)
    (h : PowerProfile β m p a r n (C*cells)) {L : ℝ} (hl : 1 ≤ L)
    (k₀ : ℕ) (hk : k ≤ k₀ * cells)
    (f : Config n → Fin k → Slot n → ℂ)
    (hf : Continuous (fun U i => smearedGluinoRow a (f U i)))
    (hs : ∀ U, gaugeDensity β U ≠ 0 → ∀ i, physicalLen a (f U i) ≤ L) :
    ‖expectation β m k (fun U i => smearedGluinoRow a (f U i))‖ ≤
      (Real.exp (r*C/2) * L ^ k₀) ^ cells := by
  have hl' : 0 ≤ L := le_trans zero_le_one hl
  rw [mul_pow,← pow_mul,expectation]
  apply profile_cancel β m p r e hm hp ha hr hc cells h (pow_nonneg hl' _)
  apply (numerator_bound β m p a e hm hp ha _ hf ?_).2
  intro U hu
  simp only [cost,spacing ha]
  calc
    _ ≤ ∏ _i : Fin k, L := Finset.prod_le_prod (fun _ _ => physicalLen_nn _ _)
      (fun i _ => hs U hu i)
    _ = L ^ k := by simp
    _ ≤ _ := pow_le_pow_right₀ hl hk

#print axioms XuGap.WardGram.many_rows

end XuGap.WardGram
