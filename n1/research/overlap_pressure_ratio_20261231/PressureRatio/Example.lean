import PressureRatio.Inputs
import VacuumShare.Boundary

/-! Keep the analytic family from VacuumShare.Example and first change only its volume. The bare matching and all real and complex data stay fixed. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

def larger : Model := { exampleRow 1 with V := fun i => (Real.exp i)^2 }

def exponential (t : ℝ) (i : ℕ) := Real.exp (-(t * Real.exp i))

theorem larger_point : JointPoint larger := by
  refine ⟨0,fun i N => ⟨0,by norm_num [larger,exampleRow],?_,?_⟩⟩
  · change Real.exp (-(0*larger.V i)) ≤ ‖(exampleRow 1).FP i N 0‖
    have b := actual 1 i N (0 : ℝ)
    rw [Complex.ofReal_zero] at b
    rw [b,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,zero_mul,neg_zero]
    positivity
  · simp [larger,exampleRow]

theorem larger_frame : Frame larger := by
  have h := example_frame (t := 1) zero_le_one
  obtain ⟨A,w⟩ := larger_point
  refine ⟨h.R,h.lo,h.hi,h.C₁,h.space,h.kpos,?_,?_,?_,?_,h.real,h.ratio,?_,h.smooth,h.rate,
    h.same,h.shift⟩
  · exact fun i => one_le_pow₀ (Real.one_le_exp (Nat.cast_nonneg i))
  · intro i
    change 2*(Real.exp i)^2 ≤ Real.exp ((↑(i+1) : ℝ)) ^ 2
    rw [Nat.cast_add,Nat.cast_one,Real.exp_add,mul_pow,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.add_one_le_exp 1]) (sq_nonneg _)
  · obtain ⟨M,e⟩ := h.size
    refine ⟨|M|,fun i N => ⟨(e i N).1,(e i N).2.1,fun z hz => ?_⟩⟩
    obtain ⟨a,b⟩ := (e i N).2.2 z hz
    have m : Real.exp (M * (exampleRow 1).V i) ≤ Real.exp (|M| * larger.V i) := by
      apply Real.exp_le_exp.mpr
      change M * Real.exp i ≤ |M| * (Real.exp i)^2
      apply (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      exact mul_le_mul_of_nonneg_left (by nlinarith [Real.one_le_exp (Nat.cast_nonneg i : (0:ℝ) ≤ i)])
        (abs_nonneg _)
    exact ⟨a.trans m,b.trans m⟩
  · exact ⟨0,fun _ _ => ⟨0,by norm_num [larger,exampleRow],by simp [larger,exampleRow]⟩⟩
  · exact ⟨A,fun i N => by obtain ⟨x,hx,p,_⟩ := w i N; exact ⟨x,hx,p⟩⟩

end PressureRatio

#print axioms PressureRatio.larger_point
#print axioms PressureRatio.larger_frame
