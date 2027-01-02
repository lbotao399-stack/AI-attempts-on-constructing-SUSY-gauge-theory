import ExactContacts.ChiralCap
import ExactContacts.PairBase

/-!
# One test-independent strength for all physical tori
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def strength (n : ℕ) := ((n:ℝ)⁻¹^10)^(n^4)

theorem strength_pos (n : ℕ) [NeZero n] : 0 < strength n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold strength
  positivity

theorem strength_le (n : ℕ) [NeZero n] : strength n ≤ 1 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn))

theorem probe_loss {K d q : ℝ} (k : 1 ≤ K) (p : 0 < d) (h : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ β : ℝ, 0 ≤ β →
      ∀ w : Point n → Point n → ℝ, (∀ x y, w x y ≤ K) →
        strength n * chiralIntegral β w 1 ≤ q^(n^4) *
          (Real.exp β^(6*n^4) * (d*(n:ℝ)⁻¹^9)^(n^4)) := by
  have b := zero_lt_one.trans_le k
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.eventually_le_const
    (show 0 < q*d/(36*K) by positivity)] with n t
  intro _ β v w a
  refine le_trans (mul_le_mul_of_nonneg_left (chiral_cap v k a) (strength_pos n).le) ?_
  rw [strength,←mul_assoc,←mul_pow,mul_left_comm (q^_) _,mul_comm _ (Real.exp _^_),←mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [show (n:ℝ)⁻¹^10 * (36*K) = (n:ℝ)⁻¹*(36*K)*(n:ℝ)⁻¹^9 by ring,←mul_assoc q d]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp t) (by positivity)

variable {f : ℝ → ℝ} {x c : ℝ}

theorem Bracket.relative (h : Bracket f x) (n : ℕ) [NeZero n]
    (a : strength n * f 1 ≤ c) :
    x ≤ f (strength n) / (strength n)^4 ∧
    f (strength n) / (strength n)^4 ≤ x + c := by
  have p := strength_pos n
  refine ⟨(le_div_iff₀' (pow_pos p 4)).mpr (h.upper _ p.le), (div_le_iff₀' (pow_pos p 4)).mpr ?_⟩
  linarith only [h.error _ p.le (strength_le n),mul_le_mul_of_nonneg_left a (pow_pos p 4).le]

end ExactContacts.Marked
