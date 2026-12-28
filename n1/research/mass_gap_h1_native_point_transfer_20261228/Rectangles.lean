import D4Bridge.RawBlocks
import XuGap.PhysicalLift

/-!
# Unequal original cuts from a single point form

The common bounding cut is strictly positive even if one or both
rectangle indices vanish. The smaller cut on either side is exact.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)

    (e : ℕ → ℝ) (A : PointForm S.resolution.pieces)

def fifthArray (l m i : ℕ) : H →L[ℂ] H :=
  (↑((e i)⁻¹ ^ 5) : ℂ) • A.op (S.input (e i*l)) (S.input (e i*m)) 0

theorem fifth_element (l m i : ℕ) (u v : H) :
    ⟪u,fifthArray S e A l m i v⟫_ℂ = (↑((e i)⁻¹ ^ 5) : ℂ) *
      A.read 0 ((S.input (e i*l)).includeBand u) ((S.input (e i*m)).includeBand v) := by
  rw [fifthArray,ContinuousLinearMap.smul_apply,inner_smul_right,A.op_element]

theorem fifth_square (i : ℕ) :
    fifthArray S e A 1 1 i = (↑((e i)⁻¹ ^ 5) : ℂ) • originOp A (e i) := by
  rw [fifthArray,Nat.cast_one,mul_one]
  rfl

theorem fifth_common (l m i : ℕ) {b : ℝ} (hl : e i*l ≤ b) (hm : e i*m ≤ b) :
    fifthArray S e A l m i = S.cut (e i*l) *
      ((↑((e i)⁻¹ ^ 5) : ℂ) • originOp A b) * S.cut (e i*m) := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [fifth_element,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← (S.cut_band _).hermitian,ContinuousLinearMap.smul_apply,inner_smul_right,
      originOp,physicalPoint_element,S.include_twice hl,S.include_twice hm]

theorem fifth_raw (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    {B : ℝ} {n : ℕ} (g : FieldGrowth (originOp A) 5 B n) :
    Raw S e (fifthArray S e A) (B*2^(5+n)) (5+n) := by
  refine ⟨fun {l j} h m i => ?_,fun l {m k} h i => ?_,fun l m i => ?_⟩
  · ext v
    apply ext_inner_left ℂ
    intro u
    have hb : e i*l ≤ e i*j := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (he i).le
    rw [ContinuousLinearMap.mul_apply,← (S.cut_band _).hermitian,
      fifth_element,S.include_twice hb,fifth_element]
  · ext v
    apply ext_inner_left ℂ
    intro u
    have hb : e i*m ≤ e i*k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (he i).le
    rw [ContinuousLinearMap.mul_apply,fifth_element,S.include_twice hb,fifth_element]
  · let b := 1+(l:ℝ)+m
    have hb : 1 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) m]
    have hl : e i*l ≤ e i*b := mul_le_mul_of_nonneg_left
      (by unfold b; linarith [Nat.cast_nonneg (α := ℝ) m]) (he i).le
    have hm : e i*m ≤ e i*b := mul_le_mul_of_nonneg_left
      (by unfold b; linarith [Nat.cast_nonneg (α := ℝ) l]) (he i).le
    have h := g.scaled (p:=5) (by norm_num) ((one_le_inv₀ (he i)).mpr (hu i))
      (zero_lt_one.trans_le hb)
    rw [div_inv_eq_mul,mul_comm b,show (5:ℝ) = ((5 : ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    rw [fifth_common S e A l m i hl hm]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (S.cut_band _).contraction).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (S.cut_band _).contraction).trans (h.trans ?_))))
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show 1+b ≤ 2*b by linarith) _) g.constant

#print axioms XuGap.NativeSchwartz.fifthArray
#print axioms XuGap.NativeSchwartz.fifth_element
#print axioms XuGap.NativeSchwartz.fifth_square
#print axioms XuGap.NativeSchwartz.fifth_common
#print axioms XuGap.NativeSchwartz.fifth_raw
end XuGap.NativeSchwartz
