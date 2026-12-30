import XuGap.WardDeflatedSpectral
import XuGap.WardDefectPartial

/-!
# No correction of rank k can beat the tail beyond k slots
-/

noncomputable section
open XuGap.ActualU1PolaritySpectralU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

variable [Nonempty I]

theorem projected_lower (v : I → ℝ) {P : Matrix I I ℂ} {k : ℕ}
    (hs : Pᴴ = P) (hp : P * P = P) (hr : Fintype.card I - P.trace.re ≤ (k:ℝ)) :
    residual (fun i => v i ^ 2) k ≤ 1 + energy (P * spec (frame A) v) := by
  rw [← projected_sum A _ hs hp]
  exact fractional_min _ (fun i => sq_nonneg _) (fits_diag A hs hp hr)

theorem outside_budget (Y : Matrix I I ℂ) :
    (Fintype.card I:ℝ) - (outside Y).trace.re = (Y.rank:ℝ) := by
  rw [outside_trace,Complex.natCast_re,missing,Nat.cast_sub Y.rank_le_card_width,
    sub_sub_cancel]

theorem outside_loss (B Y : Matrix I I ℂ) :
    energy (outside Y * B) ≤ energy (B-Y) := by
  have he : outside Y * Y = 0 := by
    rw [outside,Matrix.sub_mul,Matrix.one_mul,green_recover,sub_self]
  have h := split_target (outside Y) (outside_star Y) (outside_square Y) (B-Y)
  rwa [Matrix.mul_sub,he,sub_zero] at h

theorem correction (v : I → ℝ) (k : ℕ) :
    residual (fun i => v i ^ 2) k ≤ rankCost (spec (frame A) v) k := by
  apply le_rankCost
  intro Y hy
  have h : Fintype.card I - (outside Y).trace.re ≤ (k:ℝ) := by
    rw [outside_budget]
    exact_mod_cast hy
  exact (projected_lower A v (outside_star Y) (outside_square Y) h).trans
    (add_le_add_left (outside_loss _ Y) _)

#print axioms XuGap.WardDeflated.projected_lower
#print axioms XuGap.WardDeflated.outside_budget
#print axioms XuGap.WardDeflated.outside_loss
#print axioms XuGap.WardDeflated.correction

end XuGap.WardDeflated
