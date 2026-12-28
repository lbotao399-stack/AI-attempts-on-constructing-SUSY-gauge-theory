import D4Bridge.RingTensor

/-! Unequal projected blocks share the real scaling exponent. The
integer in the polynomial envelope only bounds that exponent above. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)

    (e : ℕ → ℝ) (A : PointForm S.resolution.pieces) (d : ℝ)

def rateArray (l m i : ℕ) : H →L[ℂ] H :=
  (↑((e i)^(-d)) : ℂ) • A.op (S.input (e i*l)) (S.input (e i*m)) 0

theorem rate_element (l m i : ℕ) (u v : H) :
    ⟪u,rateArray S e A d l m i v⟫_ℂ = (↑((e i)^(-d)) : ℂ) *
      A.read 0 ((S.input (e i*l)).includeBand u) ((S.input (e i*m)).includeBand v) := by
  rw [rateArray,ContinuousLinearMap.smul_apply,inner_smul_right,A.op_element]

theorem rate_square (i : ℕ) :
    rateArray S e A d 1 1 i = (↑((e i)^(-d)) : ℂ) • originOp A (e i) := by
  rw [rateArray,Nat.cast_one,mul_one]
  rfl

theorem rate_common (l m i : ℕ) {b : ℝ} (hl : e i*l ≤ b) (hm : e i*m ≤ b) :
    rateArray S e A d l m i = S.cut (e i*l) *
      ((↑((e i)^(-d)) : ℂ) • originOp A b) * S.cut (e i*m) := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [rate_element,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← (S.cut_band _).hermitian,ContinuousLinearMap.smul_apply,inner_smul_right,
      originOp,physicalPoint_element,S.include_twice hl,S.include_twice hm]

theorem rate_raw (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    {B : ℝ} {p n : ℕ} (hp : d ≤ p) (g : FieldGrowth (originOp A) d B n) :
    Raw S e (rateArray S e A d) (B*2^(p+n)) (p+n) := by
  refine ⟨fun {l j} h m i => ?_,fun l {m k} h i => ?_,fun l m i => ?_⟩
  · ext v
    apply ext_inner_left ℂ
    intro u
    have hb : e i*l ≤ e i*j := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (he i).le
    rw [ContinuousLinearMap.mul_apply,← (S.cut_band _).hermitian,
      rate_element,S.include_twice hb,rate_element]
  · ext v
    apply ext_inner_left ℂ
    intro u
    have hb : e i*m ≤ e i*k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (he i).le
    rw [ContinuousLinearMap.mul_apply,rate_element,S.include_twice hb,rate_element]
  · let b := 1+(l:ℝ)+m
    have hb : 1 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) m]
    have hl : e i*l ≤ e i*b := mul_le_mul_of_nonneg_left
      (by unfold b; linarith [Nat.cast_nonneg (α := ℝ) m]) (he i).le
    have hm : e i*m ≤ e i*b := mul_le_mul_of_nonneg_left
      (by unfold b; linarith [Nat.cast_nonneg (α := ℝ) l]) (he i).le
    have h := g.scaled hp ((one_le_inv₀ (he i)).mpr (hu i))
      (zero_lt_one.trans_le hb)
    rw [div_inv_eq_mul,mul_comm b,Real.inv_rpow (he i).le,← Real.rpow_neg (he i).le] at h
    rw [rate_common S e A d l m i hl hm]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (S.cut_band _).contraction).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (S.cut_band _).contraction).trans (h.trans ?_))))
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show 1+b ≤ 2*b by linarith) _) g.constant

#print axioms XuGap.NativeSchwartz.rateArray
#print axioms XuGap.NativeSchwartz.rate_element
#print axioms XuGap.NativeSchwartz.rate_square
#print axioms XuGap.NativeSchwartz.rate_common
#print axioms XuGap.NativeSchwartz.rate_raw
end XuGap.NativeSchwartz
