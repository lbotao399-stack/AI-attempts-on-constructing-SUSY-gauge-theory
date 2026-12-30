import Contacts

/-! Explicit partial matchings, saturation and ordered balance. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Finset
open scoped Matrix
namespace Contact1655

theorem alt_congr {α : Type} (w : α → ℂ) (l : List α) (f g : List α → ℂ)
    (h : ∀ t, t.length + 1 = l.length → f t = g t) :
    alt w l f = alt w l g := by
  simpa only [one_mul] using alt_factor w l f g 1 (fun t ht => by rw [one_mul,h t ht])

theorem alt_zero {α : Type} (w : α → ℂ) (l : List α) (f : List α → ℂ)
    (h : ∀ t, t.length + 1 = l.length → f t = 0) :
    alt w l f = 0 := by
  simpa only [zero_mul] using alt_factor w l f f 0 (fun t ht => by rw [zero_mul,h t ht])

variable {I : Type} [Fintype I]
abbrev Rows (I : Type) := List (Row I)
def hh (A : Mat I) (x y : Row I) := prod x (force A y)

variable [LinearOrder I]
def unreduced (A : Mat I) (os es : Rows I) : ℂ :=
  ordinary A (es.map (force A) ++ os)

theorem normal_eval (A : Mat I) (os : Rows I) (n : ℕ) (xs keep : Rows I)
    (h : xs.length ≤ n) :
    normal (hh A) (unreduced A os) n xs keep =
    stack (force A) xs (actRows false (exponential A) (keep.map (force A) ++ os)) := by
  induction n generalizing xs keep with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at h
      rw [normal,subtract_contacts,ih _ _ (by omega)]
      refine congrArg₂ (· - ·) rfl ?_
      apply alt_congr
      intro t ht
      exact ih _ _ (by omega)

def expanded (A : Mat I) (es os : Rows I) :=
  normal (hh A) (unreduced A os) es.length es.reverse []

theorem expanded_eq (A : Mat I) (es os : Rows I) :
    expanded A es os = corrected A es.reverse os := by
  rw [expanded,normal_eval A os _ _ _ (by simp)]
  rfl

theorem full_formula (A : Mat I) (sk : Aᵀ = -A) (es os : Rows I) :
    expanded A es os = pair es.reverse os (ordinary A) := by
  rw [expanded_eq,finish A sk]

omit [LinearOrder I] in
theorem pair_sub (xs os : Rows I) (f g : Rows I → ℂ) :
    pair xs os (fun rs => f rs - g rs) = pair xs os f - pair xs os g := by
  have h (w : Row I → ℂ) (l : Rows I) (p q : Rows I → ℂ) :
      alt w l (fun t => p t - q t) = alt w l p - alt w l q := by
    induction l generalizing p q with
    | nil => simp [alt]
    | cons a l ih =>
      rw [alt,alt,alt,ih (fun t => p (a :: t)) (fun t => q (a :: t))]
      ring
  induction xs generalizing os with
  | nil => rfl
  | cons x xs ih =>
    simp only [pair] at ih ⊢
    simp only [mixed,ih]
    rw [h _ _ (fun t => pair xs t f) (fun t => pair xs t g)]
    ring

omit [LinearOrder I] in
theorem pair_vanish (xs os : Rows I) (f : Rows I → ℂ)
    (h : ∀ t : Rows I, t.length + xs.length = os.length → f t = 0) :
    pair xs os f = 0 := by
  induction xs generalizing os with
  | nil => exact h os rfl
  | cons x xs ih =>
    rw [pair,mixed,neg_eq_zero]
    apply alt_zero
    intro t ht
    apply ih
    intro u hu
    apply h
    rw [List.length_cons]
    omega

theorem surplus (A : Mat I) (sk : Aᵀ = -A) (es os : Rows I)
    (h : os.length < es.length ∨ Fintype.card I + es.length < os.length ∨
      (os.length + es.length) % 2 ≠ Fintype.card I % 2) :
    source A es os = 0 := by
  rw [identity16 A sk]
  apply mul_eq_zero_of_right
  apply pair_vanish
  intro t ht
  rw [List.length_reverse] at ht
  rw [ordinary,actRows_at]
  apply odd_rows sk (exp_vac A) (exp_spread A sk)
  rw [card_univ]
  omega

/-- The usual determinant expanded down the last row with a first-column
sign of (-1)^(k-1). xs is the reversed equation list. -/
def lastDet : Rows I → Rows I → ℂ
  | [], os => if os.length = 0 then 1 else 0
  | x :: xs, os => (-1:ℂ)^xs.length * alt (prod x) os (lastDet xs)

omit [LinearOrder I] in
theorem matched (xs os : Rows I) (h : xs.length = os.length) (f : Rows I → ℂ) :
    pair xs os f =
    (-1:ℂ)^(xs.length + xs.length.choose 2) * lastDet xs os * f [] := by
  induction xs generalizing os with
  | nil =>
    have : os = [] := List.eq_nil_of_length_eq_zero h.symm
    subst os
    simp [pair,mixed,lastDet]
  | cons x xs ih =>
    rw [pair,mixed,lastDet]
    have e := alt_factor (prod x) os (fun t => pair xs t f) (lastDet xs)
      ((-1:ℂ)^(xs.length + xs.length.choose 2) * f []) (by
        intro t ht
        rw [ih t (by rw [List.length_cons] at h; omega)]
        ring)
    rw [e,List.length_cons,Nat.choose_succ_succ xs.length 1,Nat.choose_one_right]
    have a : (-1:ℂ)^xs.length * (-1:ℂ)^xs.length = 1 := by
      rw [← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow]
    simp only [pow_add,pow_one]
    symm
    apply Eq.trans _ (show ((-1:ℂ)^xs.length * (-1:ℂ)^xs.length) *
      -((-1:ℂ)^xs.length * (-1:ℂ)^(xs.length.choose 2) * f [] *
        alt (prod x) os (lastDet xs)) = _ by rw [a,one_mul])
    ring

theorem balanced_field (A : Mat I) (sk : Aᵀ = -A) (es os : Rows I)
    (h : es.length = os.length) :
    corrected A es.reverse os =
      (-1:ℂ)^(es.length + es.length.choose 2) * lastDet es.reverse os * exponential A univ := by
  rw [finish A sk,matched _ _ (by simpa),List.length_reverse]
  rfl

theorem sign_cancel (k : ℕ) :
    (-1:ℂ)^((k+k).choose 2) * (-1:ℂ)^(k+k.choose 2) = (-1:ℂ)^(k.choose 2) := by
  have e (n : ℕ) : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by
    rw [← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow]
  have a (n : ℕ) : (-1:ℂ)^((n+n).choose 2) = (-1:ℂ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+(n+1) = (n+n+1)+1 by omega,
        Nat.choose_succ_succ (n+n+1) 1,Nat.choose_one_right,
        Nat.choose_succ_succ (n+n) 1,Nat.choose_one_right,
        pow_add _ (n+n+1) _,pow_add _ (n+n) ((n+n).choose 2),ih,
        pow_succ _ (n+n),pow_add _ n n,e,pow_succ _ n]
      ring
  rw [a,pow_add,← mul_assoc,e,one_mul]

def minor (es os : Rows I) : ℂ := (-1:ℂ)^(es.length.choose 2) * lastDet es.reverse os

theorem balanced (A : Mat I) (sk : Aᵀ = -A) (es os : Rows I) (h : es.length = os.length) :
    source A es os = minor es os * exponential A univ := by
  rw [source,balanced_field A sk _ _ h,← h,← mul_assoc,← mul_assoc,sign_cancel,minor]

end Contact1655
