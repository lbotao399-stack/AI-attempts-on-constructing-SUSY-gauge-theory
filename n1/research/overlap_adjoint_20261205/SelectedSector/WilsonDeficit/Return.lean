import CappedModes.Comparison

/-! Wilson trace calculation adapted from Paper.PairFlip in HoppingTrace.lean, commit 4da3d46312ee5d14b7c90e0e6d07d9a11a8f9d4e, for the U01 WilsonFrame and its complex scalars. -/
namespace XuGap.WilsonDeficit
noncomputable section
open scoped BigOperators

section
open Matrix ActualU1WilsonGapAlgebraU01
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Each of the four Wilson increments minus the identity is unitary.
The scalar part is three times the identity. -/
theorem seven [Nonempty n] (W : WilsonFrame n) : ‖W.H0‖ ≤ 7 := by
  have p (i) : star (W.inc i-1)*(W.inc i-1) = 1 := by
    rw [star_sub,star_one,sub_mul,mul_sub,W.self_inc,mul_one,one_mul]
    abel
  have u (i) : ‖W.inc i-1‖ = 1 := CStarRing.norm_of_mem_unitary
    ⟨p i,mul_eq_one_comm.mp (p i)⟩
  have e : W.H0 = (3:ℝ) • (1:Op n) + ∑ i, (W.inc i-1) := by
    rw [WilsonFrame.H0,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin]
    module
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans ?_)
  simp only [norm_smul,norm_one,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤3),u,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_num

omit [DecidableEq n] in
theorem nonneg_trace {M : Op n} (p : 0 ≤ M) : 0 ≤ (trace M).re := by
  simpa using (Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg p)).1

omit [DecidableEq n] in
/-- The squared Hilbert-Schmidt norm of the skew part is bounded
by that of the original matrix. -/
theorem skew_trace (A : Op n) :
    (trace (star (A-star A)*(A-star A))).re ≤ 4*(trace (A*star A)).re := by
  have p := nonneg_trace (star_mul_self_nonneg (A+star A))
  simp only [star_add,star_sub,star_star,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,trace_mul_comm (star A) A] at p ⊢
  linarith only [p]

/-- Different axes are orthogonal in the trace even when the
covariant translations do not commute. -/
theorem mixed_trace [Nonempty n] (W : WilsonFrame n) (i j : Fin 4) (ij : i ≠ j) :
    trace (star (W.gamma i * W.diff i) * (W.gamma j * W.diff j)) = 0 := by
  let X := W.gamma i * W.diff i
  let Y := W.gamma j * W.diff j
  have h : Commute (W.gamma i) (star X) := by
    unfold X
    rw [star_mul,W.diff_skew,W.gammaSA i]
    exact (W.spin_diff i i).neg_right.mul_right (Commute.refl _)
  have q : W.gamma i * Y = -(Y * W.gamma i) := by
    unfold Y
    rw [← Matrix.mul_assoc,W.cliff i j ij,neg_mul,Matrix.mul_assoc, (W.spin_diff i j).eq,
      ← Matrix.mul_assoc]
  have z : trace (star X * Y) = -trace (star X * Y) := by
    calc
      _ = trace (W.gamma i * W.gamma i * (star X * Y)) := by rw [W.gammaSq,one_mul]
      _ = _ := by
        rw [Matrix.mul_assoc,trace_mul_comm (W.gamma i),← Matrix.mul_assoc (W.gamma i),h.eq,
          Matrix.mul_assoc (star X),q,Matrix.mul_neg,neg_mul,trace_neg,Matrix.mul_assoc,
          Matrix.mul_assoc,W.gammaSq,mul_one]
  exact (mul_eq_zero.mp (show (2:ℂ)*trace (star X*Y) = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]
    exact z)).resolve_left two_ne_zero

theorem diagonal_trace [Nonempty n] (W : WilsonFrame n) (i : Fin 4)
    (h : trace (W.T i * W.T i) = 0) :
    trace (star (W.gamma i * W.diff i) * (W.gamma i * W.diff i)) =
      (Fintype.card n : ℂ)/2 := by
  have q : trace (star (W.T i)*star (W.T i)) = 0 := by
    rw [← star_mul,Matrix.star_eq_conjTranspose,trace_conjTranspose,h,star_zero]
  rw [star_mul,W.gammaSA i,Matrix.mul_assoc,
    ← Matrix.mul_assoc (W.gamma i),W.gammaSq,Matrix.one_mul, W.diff_skew,neg_mul]
  simp only [WilsonFrame.diff,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    W.shiftL i,W.shiftR i,trace_neg,trace_smul,trace_sub,h,q,trace_one]
  ring

theorem skew_cost [Nonempty n] (W : WilsonFrame n) (h : ∀ i, trace (W.T i * W.T i) = 0) :
    (trace (star (W.H0-star W.H0)*(W.H0-star W.H0))).re = 8*Fintype.card n := by
  let X := fun i => W.gamma i*W.diff i
  have a : W.H0-star W.H0 = (2:ℝ) • ∑ i, X i := by
    rw [WilsonFrame.H0,star_add,star_neg,star_one,star_sum,add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W.star_inc,WilsonFrame.inc,two_smul]
    unfold X
    abel
  have e : trace (star (∑ i, X i)*(∑ i, X i)) = 2*(Fintype.card n:ℂ) := by
    rw [star_sum,Matrix.sum_mul,trace_sum]
    have b (i) : trace (star (X i)*(∑ j, X j)) = (Fintype.card n:ℂ)/2 := by
      rw [Matrix.mul_sum,trace_sum,Finset.sum_eq_single i]
      · exact diagonal_trace W i (h i)
      · exact fun j _ hj => mixed_trace W i j hj.symm
      · simp
    simp only [b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  rw [a,star_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,e]
  simp
  ring

end

/-! The two-step trace vanishes for the one-link, four-seam U01 shifts from side three onward. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "H" => wilsonH U
local notation "X" => wilsonX U
local notation "J" => polarity (wilsonH U)
local notation "N" => Fintype.card (Slot n)

include hn

theorem no_cycle (x : Site n) (i : Fin 4) : advance (advance x i) i ≠ x := by
  intro w
  have h := ActualU2APShiftPower.coord_advancePow x i 2
  rw [pow_two,Equiv.Perm.mul_apply] at h
  change (coord (advance (advance x i) i) i).val = _ at h
  rw [w] at h
  let a := (coord x i).val
  have b : a < n := (coord x i).isLt
  have e : a = (a+2)%n := h
  by_cases u : a+2 < n
  · rw [Nat.mod_eq_of_lt u] at e
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem no_return (i : Fin 4) : trace (shift U i * shift U i) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases a : q.1 = advance p.1 i
  · have b : p.1 ≠ advance q.1 i := by
      rw [a]
      exact (no_cycle hn _ i).symm
    simp only [shift,b,false_and,ite_false,mul_zero]
  simp only [shift,a,false_and,ite_false,zero_mul]

theorem wilson_skew : (trace (star (X-star X)*(X-star X))).re = 8*N :=
  skew_cost (actualWilsonFrame U) (no_return U hn)

end

end
end XuGap.WilsonDeficit
#print axioms XuGap.WilsonDeficit.seven
#print axioms XuGap.WilsonDeficit.nonneg_trace
#print axioms XuGap.WilsonDeficit.skew_trace
#print axioms XuGap.WilsonDeficit.mixed_trace
#print axioms XuGap.WilsonDeficit.diagonal_trace
#print axioms XuGap.WilsonDeficit.skew_cost
#print axioms XuGap.WilsonDeficit.no_cycle
#print axioms XuGap.WilsonDeficit.no_return
#print axioms XuGap.WilsonDeficit.wilson_skew
