import XuGap.EuclideanInsert

/-! An arbitrary positive Euclidean separation. The constants retain their dependence on the separation. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) {r : ℝ}

def heat (r : ℝ) (p : FourMomentum) : ℂ := Real.exp (-(r * max p.1 0))

theorem heat_zero (r : ℝ) : heat r 0 = 1 := by simp [heat]

theorem heat_add (r t : ℝ) (p : FourMomentum) :
    heat (r+t) p = heat r p * heat t p := by
  rw [heat,heat,heat,add_mul,neg_add,Real.exp_add,Complex.ofReal_mul]

theorem heat_bounded (hr : 0 ≤ r) : BoundedSymbol (heat r) := by
  refine ⟨by unfold heat; fun_prop,1,fun p => ?_⟩
  rw [heat,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hr (le_max_right _ _))

theorem heat_slice (hr : 0 < r) (j : ℕ) (p : FourMomentum) :
    ‖sliceSymbol j p * heat r p‖ ≤ Real.exp (-(r*j)) := by
  rw [norm_mul,heat,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,sliceSymbol]
  split
  next h =>
    rw [norm_one,one_mul,Real.exp_le_exp,neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ hr.le
    rcases h.1 with rfl|hp
    · simpa only [Nat.cast_zero] using (le_max_right p.1 0)
    exact hp.le.trans (le_max_left _ _)
  rw [norm_zero,zero_mul]
  exact (Real.exp_pos _).le

theorem heat_polynomial (hr : 0 < r) (m j : ℕ) :
    (1+(j:ℝ))^m * Real.exp (-(r*j)) ≤ Real.exp r * m.factorial / r^m := by
  have h := Real.pow_div_factorial_le_exp (r*(1+(j:ℝ))) (by positivity) m
  rw [div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ)),mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := r^m * (1+(j:ℝ))^m * Real.exp (-(r*j))) (by exact le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,← Real.exp_add,mul_add,mul_one,add_neg_cancel_right]

theorem heat_bound (hr : 0 < r) (m j : ℕ) (v : H) :
    (1+(j:ℝ))^m * ‖J.resolution.band j (J.read (heat r) v)‖ ≤
      (Real.exp r * m.factorial / r^m) * ‖v‖ := by
  have h : ‖J.resolution.band j * J.read (heat r)‖ ≤ Real.exp (-(r*j)) := by
    change ‖J.read (sliceSymbol j) * J.read (heat r)‖ ≤ _
    rw [← J.mul (slice_bounded _) (heat_bounded hr.le)]
    exact J.cost ((slice_bounded _).product (heat_bounded hr.le)) _ (heat_slice hr j)
  refine (mul_le_mul_of_nonneg_left
    ((J.resolution.band j * J.read (heat r)).le_of_opNorm_le h v) (by positivity :
      0 ≤ (1+(j:ℝ))^m)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (heat_polynomial hr _ _) (norm_nonneg _)

def smoothed (hr : 0 < r) : H →ₗ[ℂ] J.resolution.smooth :=
  (J.read (heat r)).toLinearMap.codRestrict _ fun v m =>
    ⟨(Real.exp r * m.factorial / r^m) * ‖v‖,fun j => heat_bound J hr m j v⟩

theorem smooth_cost (hr : 0 < r) (m : ℕ) (v : H) :
    J.resolution.pieces.p m (smoothed J hr v) ≤ Real.exp r * m.factorial / r^m * ‖v‖ :=
  J.resolution.pieces.least (fun j => heat_bound J hr m j v)

#print axioms XuGap.NativeSchwartz.heat
#print axioms XuGap.NativeSchwartz.heat_zero
#print axioms XuGap.NativeSchwartz.heat_add
#print axioms XuGap.NativeSchwartz.heat_bounded
#print axioms XuGap.NativeSchwartz.heat_slice
#print axioms XuGap.NativeSchwartz.heat_polynomial
#print axioms XuGap.NativeSchwartz.heat_bound
#print axioms XuGap.NativeSchwartz.smoothed
#print axioms XuGap.NativeSchwartz.smooth_cost
end XuGap.NativeSchwartz
