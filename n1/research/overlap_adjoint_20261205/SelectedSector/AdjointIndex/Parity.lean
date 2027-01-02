import AdjointIndex.Contact

/-! The sign of the oriented Pfaffian under mass reversal is fixed by its first nonzero coefficient. The fourth power alone does not fix this sign. -/
namespace XuGap.AdjointIndex
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0

open Polynomial
open MassPolynomial (pf)
open MeasureTheory
local notation "p" => pf U

theorem flip_coeff (q : ℝ[X]) (j : ℕ) :
    (q.comp (-X)).coeff j = (-1:ℝ)^j * q.coeff j := by
  induction q using Polynomial.induction_on' with
  | add q t a b => rw [add_comp,coeff_add,coeff_add,a,b,mul_add]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      show -(X:ℝ[X]) = C (-1)*X by simp,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst k; exact mul_comm _ _
    rw [mul_zero]

include z even in
theorem power :
    ((p).comp (-X))^4 = (p)^4 := by
  rw [← pow_comp,MassPolynomial.fourth β U z even,prod_comp]
  exact Finset.prod_congr rfl fun _ _ => by rw [add_comp,C_comp,mul_comp,C_comp,
    pow_comp,X_comp,neg_sq]

include lo even hβ

include z in
theorem invariant : (p).comp (-X) = p := by
  have a := power β U z even
  rw [show 4=2*2 by rfl,pow_mul,pow_mul] at a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with b|b
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with c|c
    · exact c
    have y := congrArg (fun q : ℝ[X] => q.coeff (KernelOrder.orderAtZero U)) c
    simp only [flip_coeff,(order β U z lo even hβ).neg_one_pow,one_mul,coeff_neg] at y
    linarith [KernelOrder.positive β U z lo even]
  have y := congrArg (fun q : ℝ[X] => q.eval 1) b
  simp only [eval_pow,eval_neg,MassPolynomial.at_one β U z lo even] at y
  nlinarith [sq_nonneg (((p).comp (-X)).eval 1)]

include z in
theorem odd_coeff (j : ℕ) (h : Odd j) : (p).coeff j = 0 := by
  have y := flip_coeff (p) j
  rw [invariant β U z lo even hβ,h.neg_one_pow,neg_one_mul] at y
  linarith

include z in
theorem reflection (m : ℝ) : vacuum U (-m) = vacuum U m := by
  have y := congrArg (fun q : ℝ[X] => q.eval m) (invariant β U z lo even hβ)
  simp only [eval_comp,eval_neg,eval_X,MassPolynomial.value] at y
  exact (MassPair.real β U z (-m)).trans
    ((congrArg Complex.ofReal y).trans (MassPair.real β U z m).symm)

theorem denominator_even (m : ℝ) :
    denominator (n:=n) β (-m) = denominator (n:=n) β m := by
  unfold denominator
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  by_cases h : gaugeDensity β A = 0
  · simp [h]
  dsimp only
  rw [reflection β A h lo even hβ]

theorem odd_insertion (j : ℕ) (h : Odd j) : MassPolynomial.moment (n:=n) β j = 0 := by
  have y (A : Config n) : MassPolynomial.density β A j = 0 := by
    by_cases g : gaugeDensity β A = 0
    · rw [MassPolynomial.density,g,zero_mul]
    rw [MassPolynomial.density,odd_coeff β A g lo even hβ j h,mul_zero]
  simp only [MassPolynomial.moment,y,integral_zero]

end

end
end XuGap.AdjointIndex
#print axioms XuGap.AdjointIndex.flip_coeff
#print axioms XuGap.AdjointIndex.power
#print axioms XuGap.AdjointIndex.invariant
#print axioms XuGap.AdjointIndex.odd_coeff
#print axioms XuGap.AdjointIndex.reflection
#print axioms XuGap.AdjointIndex.denominator_even
#print axioms XuGap.AdjointIndex.odd_insertion
