import Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
set_option autoImplicit false
open Polynomial Finset Majorana1655
noncomputable section
namespace Contact1655
theorem reflection {R : Type*} [CommRing R] (n k : ℕ) :
    ((1 - X : R[X]) ^ n).coeff k = (-1 : R)^k * (n.choose k : R) := by
  have h (j : ℕ) : ((-X : R[X]) ^ j).coeff k =
      if k = j then (-1 : R)^j else 0 := by
    rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← map_neg, ← map_pow, coeff_C_mul_X_pow]
  rw [sub_eq_add_neg,add_comm,add_pow,finsetSum_coeff]
  simp only [one_pow, mul_one, coeff_mul_natCast,h,ite_mul,zero_mul,sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.cast_zero,mul_zero]
theorem bernstein {R : Type*} [CommRing R] (n k : ℕ) (a : ℕ → R) :
    (∑ j ∈ range (n+1), C (a j) * (X^j * (1-X)^(n-j)) : R[X]).coeff k =
      ∑ j ∈ range (n+1), if j ≤ k then a j * ((-1)^(k-j) * ((n-j).choose (k-j) : R)) else 0 := by
  rw [finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, coeff_X_pow_mul', reflection, mul_ite, mul_zero]

open Actual1655
theorem basis_diff (k n j : ℕ) :
    (X^j * (1-X)^n : ℂ[X]).coeff k = diffs n (unitAt k) j := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, mul_one, coeff_X_pow, diffs, unitAt]
    simp only [eq_comm (a := k) (b := j)]
  | succ n ih =>
    rw [diffs_succ, delta, ← ih j, ← ih (j+1), ← coeff_sub]
    congr 1
    rw [pow_succ, pow_succ]
    ring
open scoped Matrix
/-- One ordinary remainder of 2d unsaturated coordinates. -/
def powerTerm {d : ℕ} (p : Expansion ℂ d) : ℂ[X] :=
  ∑ j ∈ range (d+1), C (saturation p (unitAt j)) * (X^j * (1-X)^(d-j))

theorem powerTerm_eval {d : ℕ} (p : Expansion ℂ d) (m : ℂ) :
    (powerTerm p).eval m = rawPolynomial p m := by
  simp [powerTerm,eval_finsetSum,rawPolynomial]

theorem powerTerm_coeff {d : ℕ} (p : Expansion ℂ d) (k : ℕ) :
    (powerTerm p).coeff k =
    ∑ j ∈ range (d+1), if j ≤ k then
      saturation p (unitAt j) * ((-1)^(k-j) * ((d-j).choose (k-j) : ℂ)) else 0 :=
  bernstein d k _
theorem coeff_powerTerm {d : ℕ} (p : Expansion ℂ d) (k : ℕ) :
    (powerTerm p).coeff k = mass p (unitAt k) := by
  rw [mass_transform complexLaws.toLaws, saturation_finite p, powerTerm, finsetSum_coeff]
  simp only [coeff_C_mul,basis_diff]

/- Evaluation and all coefficient extractions commute with mixed
contractions, including the zero term when the row count is illegal. -/
variable {I : Type} [Fintype I]
def altP (w : Row I → ℂ) : Rows I → (Rows I → ℂ[X]) → ℂ[X]
  | [], _ => 0
  | x :: l, f => C (w x) * f l - altP w l (fun t => f (x::t))

def mixedP : Rows I → Rows I → (Rows I → ℂ[X]) → ℂ[X]
  | [], os, f => f os
  | x :: xs, os, f => -altP (prod x) os (fun t => mixedP xs t f)

omit [Fintype I] in
theorem altP_map (T : ℂ[X] → ℂ) (z : T 0 = 0)
    (sub : ∀ p q, T (p - q) = T p - T q)
    (scale : ∀ r p, T (C r * p) = r * T p)
    (w : Row I → ℂ) (os : Rows I) (f : Rows I → ℂ[X]) :
    T (altP w os f) = alt w os (fun t => T (f t)) := by
  induction os generalizing f with
  | nil => exact z
  | cons x xs ih => rw [altP,sub,scale,ih,alt]

theorem mixedP_map (T : ℂ[X] → ℂ) (z : T 0 = 0)
    (sub : ∀ p q, T (p - q) = T p - T q)
    (scale : ∀ r p, T (C r * p) = r * T p)
    (xs os : Rows I) (f : Rows I → ℂ[X]) :
    T (mixedP xs os f) = pair xs os (fun t => T (f t)) := by
  have neg (p) : T (-p) = -T p := by rw [← zero_sub p,sub,z,zero_sub]
  induction xs generalizing os with
  | nil => rfl
  | cons x xs ih =>
    rw [mixedP,neg,altP_map T z sub scale]
    simp only [ih]
    rfl

variable [LinearOrder I]
def ordP (e : Frame I) (A B : Mat I) (rs : Rows I) : ℂ[X] :=
  let d := (Fintype.card I - rs.length)/2
  if Fintype.card I = 2*d + rs.length then
    powerTerm (numerator false A B d rs e.slots) else 0

theorem ordP_eval (e : Frame I) (A B : Mat I) (a : Aᵀ = -A) (b : Bᵀ = -B)
    (rs : Rows I) (m : ℂ) :
    (ordP e A B rs).eval m = ordinary (affine A B m) rs := by
  unfold ordP
  dsimp only
  split
  · rename_i h
    rw [powerTerm_eval,← fixed_formula e A B a b rs _ h]
  · rw [eval_zero,ordinary,actRows_at]
    symm
    have sk := affine_skew A B a b m
    apply odd_rows sk (exp_vac _) (exp_spread _ sk)
    rw [card_univ]
    omega

def fullP (e : Frame I) (A B : Mat I) (es os : Rows I) : ℂ[X] :=
  C ((-1:ℂ)^((es.length + os.length).choose 2)) * mixedP es.reverse os (ordP e A B)

theorem fullP_eval (e : Frame I) (A B : Mat I) (a : Aᵀ = -A) (b : Bᵀ = -B)
    (es os : Rows I) (m : ℂ) :
    (fullP e A B es os).eval m = source (affine A B m) es os := by
  rw [fullP,eval_mul,eval_C,identity16 _ (affine_skew A B a b m)]
  have h := mixedP_map (fun p => p.eval m) (by simp) (fun p q => by simp)
    (fun r p => by simp) es.reverse os (ordP e A B)
  simp only [ordP_eval e A B a b] at h
  rw [h]

theorem fullP_coeff (e : Frame I) (A B : Mat I) (es os : Rows I) (k : ℕ) :
    (fullP e A B es os).coeff k =
      (-1:ℂ)^((es.length + os.length).choose 2) *
      pair es.reverse os (fun t => (ordP e A B t).coeff k) := by
  rw [fullP,coeff_C_mul]
  exact congrArg (_ * ·) (mixedP_map (fun p => p.coeff k)
    (by simp) (fun p q => by simp) (fun r p => by simp) _ _ _)

end Contact1655
