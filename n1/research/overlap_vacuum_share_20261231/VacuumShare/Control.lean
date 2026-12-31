import VacuumShare.Example

/-! The analytic controls meet all the common size, positivity, matching and slope requirements. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

theorem example_frame {t : ℝ} (ht : 0 ≤ t) : Frame (exampleRow t) := by
  obtain ⟨A,h⟩ := example_point ht
  refine {
    R := by norm_num [exampleRow]
    lo := le_rfl
    hi := by norm_num [exampleRow]
    C₁ := zero_lt_one
    space := by norm_num [exampleRow]
    kpos := Nat.zero_lt_one
    volume_one := fun i => Real.one_le_exp (Nat.cast_nonneg _)
    volume_step := ?_
    size := ?_
    point := ?_
    real := ?_
    ratio := ?_
    magnetic := ?_
    smooth := ?_
    rate := ?_
    same := fun _ _ => rfl
    shift := ?_ }
  · intro i
    simp only [exampleRow,Nat.cast_add,Nat.cast_one,Real.exp_add]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  · refine ⟨1+t*Real.exp 32,fun i N => ⟨differentiableOn_const _,?_,fun z hz =>
      ⟨?_,row_high ht i N z hz⟩⟩⟩
    · simp only [exampleRow]
      fun_prop
    · simp only [exampleRow,norm_one]
      exact Real.one_le_exp (by positivity)
  · refine ⟨A,fun i N => ?_⟩
    obtain ⟨y,hy,_,a⟩ := h i N
    exact ⟨y,abs_le.mpr ⟨by norm_num [exampleRow] at hy ⊢; linarith [hy.1],
      by norm_num [exampleRow] at hy ⊢; linarith [hy.2]⟩,a⟩
  · intro i N x _
    rw [actual]
    simp [exampleRow, -Complex.ofReal_exp, (Real.exp_pos _).le]
  · intro i N x _
    rw [actual]
    simp [exampleRow,Model.rat,neg_sub,-Complex.ofReal_exp]
  · refine ⟨A,fun i N => ?_⟩
    obtain ⟨y,hy,a,_⟩ := h i N
    exact ⟨y,hy,a⟩
  · intro i N x _
    simp only [exampleRow]
    fun_prop
  · refine ⟨1,zero_lt_one,1,?_⟩
    intro i N x _ y _ _
    simp [exampleRow, sub_sub_sub_cancel_right]
  · intro i N x hx
    refine ⟨x-1,⟨le_rfl,sub_le_self _ zero_le_one⟩,?_⟩
    simp only [exampleRow,Complex.sub_re,Complex.ofReal_re,Complex.natCast_re,Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.one_re]
    ring

end VacuumShare

#print axioms VacuumShare.example_frame
