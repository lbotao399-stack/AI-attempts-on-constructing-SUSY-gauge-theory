import WindowLog.Exchange
import WindowLog.Conjugate

/-! Group the three colors only after summing the ordered diagonal products. The two corrections are absolutely summable at each starting color. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}
open Set
open WindowJets (factor factor_pos factor_le)
variable {B : ℝ}
variable (p : A.PosDef) (h : Bound A O M B q)

def closedTerm (A C : Matrix G G ℝ) (i : G) (n : ℕ) :=
  (-1:ℝ)^n / ((n:ℝ)+1) * ((A*C-1)^(n+1)) i i

theorem closed_bound (s : ‖A*C-1‖ ≤ q) (i : G) (n : ℕ) :
    ‖closedTerm A C i n‖ ≤ q^(n+1) := by
  letI : Nonempty G := ⟨i⟩
  have d : ‖(-1:ℝ)^n / ((n:ℝ)+1)‖ ≤ 1 := by
    rw [norm_div,norm_pow,norm_neg,norm_one,one_pow,Real.norm_eq_abs,
      abs_of_pos (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [closedTerm,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) d).trans
    ((entry_norm _ _ _).trans ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) s _)))

theorem closed_absolute (s : ‖A*C-1‖ < 1) (i : G) :
    Summable (fun n => closedTerm A C i n) := by
  have a : Summable (fun n : ℕ => ‖A*C-1‖^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) s)
  exact Summable.of_norm_bounded a (closed_bound le_rfl i)

include h p in
theorem precision_det :
    Real.log A.det = (∑ i, localLog p O i) - ∑ i, ∑' n, ∫ u in Ioi 0, term A O i n u := by
  simp_rw [(entry_sum p h _).tsum_eq]
  rw [Finset.sum_sub_distrib,sub_sub_cancel,← log_det p,Matrix.trace]
  rfl

theorem covariance_sum (a : A.PosDef) (c : C.PosDef) (s : ‖A*C-1‖ < 1) :
    Real.log C.det = -Real.log A.det + ∑ i, ∑' n, closedTerm A C i n := by
  have e := hasSum_sum (s := Finset.univ) (f := fun i n => closedTerm A C i n)
    (fun i _ => (closed_absolute s i).hasSum)
  have b := covariance_det a c s
  have w : (∑ i, ∑' n, closedTerm A C i n) = Real.log C.det + Real.log A.det := by
    refine e.unique (b.congr_fun fun n => ?_)
    simp only [closedTerm,Matrix.trace,Finset.mul_sum]
    rfl
  rw [w]
  ring

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.closedTerm
#print axioms XuGap.WindowLog.closed_bound
#print axioms XuGap.WindowLog.closed_absolute
#print axioms XuGap.WindowLog.precision_det
#print axioms XuGap.WindowLog.covariance_sum
