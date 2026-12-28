import XuGap.ChargeOrientation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Applying one fixed signed permutation to the ordered vacuum

Calibrating the transformation on the charge matrix avoids choosing
a phase separately on different connected components.
-/

open Equiv
variable {N r : ℕ} [NeZero N]

theorem prod_pairs (f : ℕ → ℂ) (r : ℕ) :
    ∏ j : Fin (2*r), f j.val =
      ∏ j : Fin r, (f (2*j.val) * f (2*j.val+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,Fin.prod_univ_add,Fin.prod_univ_two,Fin.prod_univ_castSucc
      (f := fun j : Fin (r+1) => f (2*j.val) * f (2*j.val+1))]
    exact congrArg (· * (f (2*r) * f (2*r+1))) ih

theorem pair_product (h : 2*r = N) (c : Row N) (π : SlotPerm N) :
    ∏ j : Fin r, (c (π (first N 0 j)) * c (π (second N 0 j))) = ∏ i, c i := by
  subst N
  rw [← Equiv.prod_comp π c]
  have e := prod_pairs (fun i => c (π (posAt _ i))) r
  simpa only [posAt_index,first,second,zero_add] using e.symm

def SpinReality (A : Kernel N) (τ : SlotPerm N) (c : Row N) :=
  ∀ i j, conj (A i j) = (c i*c j) * A (τ i) (τ j)

variable (A : Kernel N) (τ : SlotPerm N) (c : Row N)

theorem pfaffian_sum (e : 2*r = N) :
    pfaffianOrdered N A =
      (∑ π : SlotPerm N, orientation π * pairs A 0 r π) / factor r := by
  unfold pfaffianOrdered
  rw [ordered_balance A _ (r := r) (by omega)]
  simp only [alternate,integrand,singles,univ_eq_empty,prod_empty,one_mul]

theorem reality_pairs (e : 2*r = N) (hr : SpinReality A τ c) (π : SlotPerm N) :
    conj (pairs A 0 r π) = (∏ i, c i) * pairs A 0 r ((τ * π) : SlotPerm N) := by
  unfold pairs
  unfold SpinReality at hr
  simp only [map_prod,hr,Perm.mul_apply]
  rw [prod_mul_distrib,pair_product e]

omit [NeZero N] in
theorem orientation_conj (π : SlotPerm N) : conj (orientation π) = orientation π := by
  simp [orientation]

theorem transform_pfaffian (e : 2*r = N) (hr : SpinReality A τ c) :
    orientation τ * conj (pfaffianOrdered N A) = (∏ i, c i) * pfaffianOrdered N A := by
  rw [pfaffian_sum A e,map_div₀,map_sum]
  have a : conj (factor r) = factor r := by simp only [factor,map_mul,map_pow,map_ofNat,map_natCast]
  rw [a,← mul_div_assoc,← mul_div_assoc]
  congr 1
  conv_rhs =>
    rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun π => orientation π * pairs A 0 r π)]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro π _
  change orientation τ * conj (orientation π * pairs A 0 r π) =
    _ * (orientation (τ * π) * pairs A 0 r ((τ * π) : SlotPerm N))
  rw [map_mul,orientation_conj,reality_pairs A τ c e hr,orientation_mul]
  ring

theorem calibrated_real (e : 2*r = N) (hr : SpinReality A τ c) (C : Kernel N)
    (hC : SpinReality C τ c) (h₁ : pfaffianOrdered N C = 1) :
    conj (pfaffianOrdered N A) = pfaffianOrdered N A := by
  have t := transform_pfaffian C τ c e hC
  rw [h₁,map_one,mul_one,mul_one] at t
  have g : orientation τ ≠ 0 := by
    intro hz
    have a := orientation_mul τ τ⁻¹
    rw [mul_inv_cancel,orientation_one,hz,zero_mul] at a
    exact one_ne_zero a
  apply mul_left_cancel₀ g
  exact (transform_pfaffian A τ c e hr).trans (by rw [t])

#print axioms XuGap.OriginalMeasure.prod_pairs
#print axioms XuGap.OriginalMeasure.pair_product
#print axioms XuGap.OriginalMeasure.pfaffian_sum
#print axioms XuGap.OriginalMeasure.reality_pairs
#print axioms XuGap.OriginalMeasure.orientation_conj
#print axioms XuGap.OriginalMeasure.transform_pfaffian
#print axioms XuGap.OriginalMeasure.calibrated_real

end XuGap.OriginalMeasure
