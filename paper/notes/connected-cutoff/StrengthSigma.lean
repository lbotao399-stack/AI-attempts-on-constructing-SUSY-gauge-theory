import StrengthWilson
import SignedSmooth
import OrderedSigned

/-! # The second signed mass coefficient controls a squared strength reading -/
namespace Paper.Reflection
open Occupied MeasureTheory ConnectedCutoff
open scoped SchwartzMap
noncomputable section
variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)

theorem chiral_two_reading (x : Fin 2 → Lattice N) (hd : x 0 ≠ x 1) (b : Fin 2 → Bool) :
    expectation β w (fun U => latticeField (x 0) U (.bilinear (b 0)) *
      latticeField (x 1) U (.bilinear (b 1))) =
    4 * sigmaSiteMoment (opposite N) (weightLaw (wilsonFamily N β hw)) (fun i => (x i,b i)) := by
  rw [weightLaw_expectation β hw]
  have hx : Function.Injective x := by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hd e).elim
    · exact (hd e.symm).elim
    · rfl
  have e := separated_reading (opposite N) (weightLaw_regular (wilsonFamily N β hw))
    (fun i => (x i,b i)) hx
  rw [show (2:ℂ)^2 = 4 by norm_num] at e
  simpa only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one] using! e

theorem chiral_two_upper (x : Fin 2 → Lattice N) (hd : x 0 ≠ x 1) (u v : Bool) :
    ‖expectation β w (fun U => latticeField (x 0) U (.bilinear u) *
      latticeField (x 1) U (.bilinear v))‖ ≤
    4 * ∑ b : Fin 2 → Bool, ‖sigmaSiteMoment (opposite N)
      (weightLaw (wilsonFamily N β hw)) (fun i => (x i,b i))‖ := by
  let b : Fin 2 → Bool := ![u,v]
  have e := congrArg norm (chiral_two_reading β hw x hd b)
  rw [norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num] at e
  refine e.le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Finset.single_le_sum (f:=fun d : Fin 2 → Bool =>
    ‖sigmaSiteMoment (opposite N) (weightLaw (wilsonFamily N β hw)) (fun i => (x i,d i))‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ b)

end
end Paper.Reflection
