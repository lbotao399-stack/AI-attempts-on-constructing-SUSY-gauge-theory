import TwistSites

/-!
# The free lower bound for all terminal widths at the original P links
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]

theorem axis_word (k : ℕ) (u : Fin 3 → FlatGrid n) :
    word k (seam 1) (asSite (axisPack u)) =
      axisPack (fun j => fullWord (twistSteps j n) k (u j)) := by
  simp only [axisPack,Fin.sum_univ_three,word_additive,word_paint (twist_match n _)]

theorem free_periodic (k : ℕ) (v : Fields n) :
    2*‖v‖ ≤ n*freeCost*‖word k (seam 1) (asSite v)‖ := by
  obtain ⟨u,rfl⟩ := axis_full v
  have a := freeCost_nonneg
  rw [axis_word]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (n*freeCost),axis_norm,axis_norm,mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (twist_floor j (u j) k) _

theorem lower_near {A : Config n} {C r : ℝ} (c : pathPrice C)
    (p : 0 ≤ r) (q : A ∈ patch 1 r) (k : ℕ) (u : Fields n) :
    2*‖u‖ ≤ n*freeCost*(‖word k (seam A) (asSite u)‖+C*r*‖u‖) := by
  have e := c n p (seam_chord A 1 q) k u
  refine (free_periodic k u).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Nat.cast_nonneg _) freeCost_nonneg))
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl e)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.axis_word
#print axioms XuGap.MagneticGrid.free_periodic
#print axioms XuGap.MagneticGrid.lower_near
