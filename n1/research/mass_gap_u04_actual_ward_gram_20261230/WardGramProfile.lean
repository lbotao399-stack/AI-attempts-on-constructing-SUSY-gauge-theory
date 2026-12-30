import XuGap.WardGramMoment

/-!
# Any fixed positive power at the lower endpoint suffices

Parametrize the threshold by a y^r. The required estimate on the
effective count is only linear in y, even when r is large.
-/

noncomputable section
namespace XuGap.WardGram

variable {n : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) (a : ℝ) (r : ℕ)

def PowerProfile (n : ℕ) [NeZero n] (M : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 1 →
    moment β m p (a*y^r) n ≤ M * y * comparison β m p (a*y^r) n

#print axioms XuGap.WardGram.PowerProfile

end XuGap.WardGram
