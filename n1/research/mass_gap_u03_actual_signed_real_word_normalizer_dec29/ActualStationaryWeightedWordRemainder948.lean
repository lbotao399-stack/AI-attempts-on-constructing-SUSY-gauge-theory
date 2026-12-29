import XuGap.ActualStationaryPolynomialReserve948
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The same original countable coefficient roster: actual cubic
word error at lower exponential rate paid by the existing stronger
complete radius cost. No new independent summed source. -/
noncomputable section
namespace XuGap.ActualStationaryWeightedWordRemainder948
variable {Λ E:Type*} [NormedAddCommGroup E]

theorem weighted_word_error (m:ℕ) (hm:0<m) (a b D t:ℝ) (hab:a<b) (hD:0≤D)
    (r:Λ→ℝ) (hr:∀ l,0≤r l) (c:Λ→ℝ) (hc:∀ l,0≤c l)
    (f:Λ→E) (hs:Summable (fun l=>c l*Real.exp (b*r l)))
    (hf:∀ l,‖f l‖≤D*c l*(1+r l)^m*Real.exp (a*r l)*|t|^3):
    Summable (fun l=>‖f l‖) ∧
      ∑' l,‖f l‖ ≤ (D*(1+(m:ℝ)/(b-a))^m*|t|^3)*(∑' l,c l*Real.exp (b*r l)):=by
  let K:=D*(1+(m:ℝ)/(b-a))^m*|t|^3
  have hK:0≤K:=by
    have hd:0<b-a:=sub_pos.mpr hab
    dsimp [K]
    positivity
  have h (l:Λ):‖f l‖≤K*(c l*Real.exp (b*r l)):=by
    refine (hf l).trans ?_
    have h:=XuGap.ActualStationaryPolynomialReserve948.weighted_polynomial_reserve m hm a b (r l) (c l) hab (hr l) (hc l)
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hD) (pow_nonneg (abs_nonneg t) 3)
    convert hh using 1 <;> dsimp [K] <;> ring
  have hb:=hs.mul_left K
  have hn:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) h hb
  exact ⟨hn,(hn.tsum_le_tsum h hb).trans_eq tsum_mul_left⟩

end XuGap.ActualStationaryWeightedWordRemainder948
end
#print axioms XuGap.ActualStationaryWeightedWordRemainder948.weighted_word_error
