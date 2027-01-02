import WindowLog.Square
import WindowLog.Local

/-! Two independent shift factors dominate each nonempty correction chain. The bound is uniform in the starting coordinate and keeps the geometric tail. -/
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

structure Bound (A : Matrix G G ℝ) (O : NativeWindowRoster G) (M B q : ℝ) : Prop where
  upper : 0 < M
  base : 0 ≤ B
  nonneg : 0 ≤ q
  small : q < 1
  column : ∀ u, 0 ≤ u → ‖actualRtilde A O u‖ ≤ factor M u * B
  error : ∀ u, 0 ≤ u → ‖actualDefect A O u‖ ≤ factor M u * q

def term (A : Matrix G G ℝ) (O : NativeWindowRoster G) (i : G) (n : ℕ) (u : ℝ) :=
  (actualRtilde A O u * (-actualDefect A O u)^(n+1)) i i

variable (h : Bound A O M B q)

include h in
theorem contraction (hu : 0 ≤ u) : ‖actualDefect A O u‖ < 1 :=
  ((h.error u hu).trans (mul_le_of_le_one_left h.nonneg (factor_le h.upper hu))).trans_lt h.small

include h in
theorem majorant (i : G) (n : ℕ) (hu : 0 ≤ u) :
    ‖term A O i n u‖ ≤ B*q^(n+1) * factor M u ^ 2 := by
  have a := h.column u hu
  have b := h.error u hu
  have z := factor_pos h.upper hu
  have f := factor_le h.upper hu
  have e : 0 ≤ factor M u * B := (norm_nonneg _).trans a
  have d : ‖(-actualDefect A O u)^(n+1)‖ ≤ (factor M u*q)^(n+1) := by
    letI : Nonempty G := ⟨i⟩
    refine (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    rwa [norm_neg]
  refine (entry_norm _ i i).trans ((norm_mul_le _ _).trans
    ((mul_le_mul a d (norm_nonneg _) e).trans ?_))
  rw [mul_pow]
  have c := mul_le_mul_of_nonneg_right (pow_le_of_le_one z.le f (Nat.succ_ne_zero n))
    (pow_nonneg h.nonneg (n+1))
  exact (mul_le_mul_of_nonneg_left c e).trans_eq (by ring)

include h in
theorem pointwise (i : G) (hu : 0 ≤ u) :
    HasSum (fun n => term A O i n u) (difference A O i u) := by
  have s := shifted_correction (A := A+u • 1) (C := actualRtilde A O u) (contraction h hu)
  let r := (Matrix.entryLinearMap ℝ ℝ i i : Matrix G G ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  exact r.hasSum s

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.Bound
#print axioms XuGap.WindowLog.term
#print axioms XuGap.WindowLog.contraction
#print axioms XuGap.WindowLog.majorant
#print axioms XuGap.WindowLog.pointwise
