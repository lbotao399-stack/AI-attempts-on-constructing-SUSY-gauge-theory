import ModeTriple

/-!
# Square sums of the zero-extended inverse and its centered differences
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]

theorem flat_count (n : ℕ) [NeZero n] : (∑ _k : FlatSite n, (1:ℝ)) = (n:ℝ)^4 := by
  simp [FlatSite,ZMod.card]

theorem size_reindex (u : FlatSite n) :
    ∑ k : FlatSite n, modeSize (k+u)^6 = ∑ k : FlatSite n, modeSize k^6 :=
  Equiv.sum_comp (Equiv.addRight u) (fun k => modeSize k^6)

theorem triple_squares (u : FlatSite n) :
    ∑ k : FlatSite n, tripleWeight k (k+u) (k-u)^2 ≤ 28*(n:ℝ)^6 := by
  have s (x y z : ℝ) : (1+x^3+y^3+z^3)^2 ≤ 4*(1+x^6+y^6+z^6) := by
    linarith only [sq_nonneg (1-x^3),sq_nonneg (1-y^3),sq_nonneg (1-z^3),
      sq_nonneg (x^3-y^3),sq_nonneg (x^3-z^3),sq_nonneg (y^3-z^3)]
  refine (sum_le_sum (s:=univ) (fun k _ => s (modeSize k) (modeSize (k+u))
    (modeSize (k-u)))).trans ?_
  simp only [sub_eq_add_neg,←mul_sum,sum_add_distrib,flat_count,size_reindex]
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
  linarith only [modeSize_sixth n,show (n:ℝ)^4 ≤ (n:ℝ)^6 from
    pow_le_pow_right₀ a (by decide)]

theorem green_squares (m n : ℕ) [NeZero n] :
    ∑ k : FlatSite n, ‖green m k‖^2 ≤ (3*rootGradient*(n:ℝ)^2)^2 := by
  have r := rootGradient_pos
  refine (sum_le_sum (s:=univ) (fun k _ => pow_le_pow_left₀ (norm_nonneg _)
    (green_bound m (k:FlatSite n)) 2)).trans ?_
  simp_rw [mul_pow,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (modeSize_second n) (sq_nonneg rootGradient),
    show 0 ≤ rootGradient^2*(n:ℝ)^4 by positivity]

theorem center_squares (m n : ℕ) [NeZero n] (i : Fin 4) :
    ∑ k : FlatSite n, ‖centeredGreen m i k‖^2 ≤ (6*greenPrice*n)^2 := by
  have p := greenPrice_pos
  refine (sum_le_sum (s:=univ) (fun k _ => pow_le_pow_left₀ (norm_nonneg _)
    (green_triple m i (k:FlatSite n)) 2)).trans ?_
  simp_rw [mul_pow,←mul_sum]
  refine (mul_le_mul_of_nonneg_left (triple_squares (n:=n) (coordinateStep i))
    (by positivity : 0 ≤ greenPrice^2*((n:ℝ)⁻¹^2)^2)).trans ?_
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (greenPrice*(n:ℝ)^3)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_count
#print axioms XuGap.MagneticGrid.size_reindex
#print axioms XuGap.MagneticGrid.triple_squares
#print axioms XuGap.MagneticGrid.green_squares
#print axioms XuGap.MagneticGrid.center_squares
