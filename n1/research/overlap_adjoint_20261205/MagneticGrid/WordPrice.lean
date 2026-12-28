import OffsetPrice

/-!
# Uniform operator comparison, including all windings
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)

variable {n : ℕ} [NeZero n]
open XuGap.ActualMagneticSignedPaths (Step stepVector axisBlocks)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
variable {A B : Config n} {r C : ℝ}

open XuGap.ActualNativeBandOperatorMoments (KOp_summable)
open XuGap.ActualNativeGlobalBand (globalWidth globalWidth_pos)

theorem lift_summable (k : ℕ) (A : Config n) (v : Fields n) : Summable (offset k A v) :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (offset_norm k A v)
    ((KOp_summable k).mul_right ‖v‖))

theorem word_sum (k : ℕ) (A : Config n) (v : Fields n) :
    word k A (asSite v) = ∑' z, offset k A v z := by
  apply PiLp.ext
  intro x
  apply PiLp.ext
  intro j
  let f := PiLp.proj (𝕜:=ℂ) 2 (fun _ : Site n => Fiber) x
  let g := PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => Spin) j
  let r := fromSpin.toContinuousLinearEquiv.toContinuousLinearMap
  have a := (r.comp (g.comp f)).hasSum (lift_summable k A v).hasSum
  have e : (fun z => (r.comp (g.comp f)) (offset k A v z)) =
      fun z => KOp k z (rowValue A (asSite v) j x z) := by
    funext z
    change fromSpin (toSpin _) = _
    exact (LinearIsometryEquiv.ofSurjective toSpin spin_surjective).symm_apply_apply _
  change HasSum (fun z => (r.comp (g.comp f)) (offset k A v z)) _ at a
  rw [e] at a
  change toSpin (∑' z, KOp k z (rowValue A (asSite v) j x z)) = _
  rw [a.tsum_eq]
  exact spin_cancel _

def pathPrice (D : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], ∀ {A B : Config n} {r : ℝ}, 0 ≤ r → nearby A B r →
    ∀ (k : ℕ) (v : Fields n), ‖word k A (asSite v) - word k B (asSite v)‖ ≤ D*r*‖v‖

theorem uniform_price : ∃ D : ℝ, 0 < D ∧ pathPrice D := by
  obtain ⟨C,hc,p⟩ := uniform_color
  refine ⟨C*(|secondMoment|+1),by positivity,?_⟩
  intro n _ A B r hr h k v
  let f (z : Index) := (1+indexLength z)^2*Real.exp (globalWidth/4*indexLength z)*‖KOp k z‖
  have hf : Summable f := KOp_weighted_summable k 2
  have b (z : Index) : ‖offset k A v z - offset k B v z‖ ≤ f z * (C*r*‖v‖) := by
    have t : 0 ≤ indexLength z := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have d : 1 ≤ Real.exp (globalWidth/4*indexLength z) :=
      Real.one_le_exp (mul_nonneg (by have := globalWidth_pos; positivity) t)
    have q : indexLength z ≤ (1+indexLength z)^2*Real.exp (globalWidth/4*indexLength z) :=
      (by nlinarith [sq_nonneg (indexLength z)] : indexLength z ≤ (1+indexLength z)^2).trans
        (le_mul_of_one_le_right (sq_nonneg _) d)
    refine (offset_chord p hc.le hr h k v z).trans ?_
    unfold f
    linarith only [mul_le_mul_of_nonneg_right q
      (show 0 ≤ ‖KOp k z‖*C*r*‖v‖ by positivity)]
  rw [word_sum,word_sum,←(lift_summable k A v).tsum_sub (lift_summable k B v)]
  have a := hf.mul_right (C*r*‖v‖)
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b a
  refine (norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum b a).trans ?_)
  rw [tsum_mul_right]
  have q : ∑' z, f z ≤ |secondMoment|+1 := (show ∑' z, f z ≤ secondMoment from
    KOp_weighted_uniform k 2).trans (by linarith [le_abs_self secondMoment])
  exact (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ C*r*‖v‖)).trans_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.lift_summable
#print axioms XuGap.MagneticGrid.word_sum
#print axioms XuGap.MagneticGrid.uniform_price
