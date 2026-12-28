import TaylorSum
import ChargedBox

/-!
# Regularized charge test implies a lower bound on the original word
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeBandOperatorMoments (KOp_summable)
open XuGap.ActualNativeGlobalBand (globalWidth globalWidth_pos)
variable {α β : Type} [Fintype α] [Fintype β]
  {T : Directions (Section α)} {v : Section α} {b : ℝ}
variable {u : Section α} {G h : ℝ} {k : ℕ}

theorem regular_price (hh : 0 < h) (low : ‖fullWord T k u‖ ≤ h/2*‖u‖)
    (d : DifferenceBounds T (fullWord T k) G h)
    (b : balancedAt h (fullWord T k) u v)
    (late : 7*G^2*h ≤ 1/1000) (paid : 7*G^2*h*secondMoment ≤ 1/16) :
    3/4*‖u‖ ≤ ‖v‖ ∧ ‖discreteSlash T v‖ ≤ 9/8*h*‖u‖ ∧
      ∀ i, ‖laplace (T i) v‖ ≤ 1/1000*h*‖u‖ := by
  have l : ‖fullWord T k u‖ ≤ h*‖u‖ :=
    low.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have a : secondAt T v (7*G^2*h^2*‖u‖) := regular_second d hh b l
  have c := balanced_control hh b
  refine ⟨?_,?_,?_⟩
  · have e := norm_le_norm_add_norm_sub v u
    rw [norm_sub_rev] at e
    apply (mul_le_mul_left hh).mp
    linarith only [low,c.2.2,mul_le_mul_of_nonneg_left e hh.le]
  · have t := word_taylor k a (by positivity)
    have z := norm_le_norm_add_norm_sub (fullWord T k v) ((1/2:ℂ) • discreteSlash T v)
    rw [norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num] at z
    linarith only [z,t,c.2.1,low,mul_le_mul_of_nonneg_right paid
      (by positivity : 0 ≤ h*‖u‖)]
  · intro i
    rw [lap_delta]
    have e := mul_le_mul_of_nonneg_right late (by positivity : 0 ≤ h*‖u‖)
    exact (a i i).trans (by linarith only [e])

theorem regular_zero (hh : 0 < h) (low : ‖fullWord T k u‖ ≤ h/2*‖u‖)
    (d : DifferenceBounds T (fullWord T k) G h)
    (b : balancedAt h (fullWord T k) u v)
    (late : 7*G^2*h ≤ 1/1000) (paid : 7*G^2*h*secondMoment ≤ 1/16)
    (test : complementBound T (6*h^2) v) : u=0 := by
  obtain ⟨e,f,g⟩ := regular_price hh low d b late paid
  have q := sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (g i) 2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  norm_num at q
  unfold complementBound at test
  by_contra ne
  have hu := norm_pos_iff.mpr ne
  linarith only [test,q,pow_le_pow_left₀ (norm_nonneg _) f 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) (sq_nonneg h),
    (by positivity : 0<h^2*‖u‖^2)]

theorem regular_floor (hh : 0 < h) (d : DifferenceBounds T (fullWord T k) G h)
    (late : 7*G^2*h ≤ 1/1000) (paid : 7*G^2*h*secondMoment ≤ 1/16)
    (test : complementBound T (6*h^2) (regularize hh (fullWord T k) u)) :
    h/2*‖u‖ ≤ ‖fullWord T k u‖ := by
  by_contra! small
  have e := regular_zero hh small.le d (regularize_balance hh _ _) late paid test
  simp [e] at small

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.regular_price
#print axioms XuGap.MagneticGrid.regular_zero
#print axioms XuGap.MagneticGrid.regular_floor
