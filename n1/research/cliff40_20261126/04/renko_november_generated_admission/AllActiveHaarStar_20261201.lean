import Std

/-!
Algebra for the all-active one-colour Haar elimination, using only Lean 4.19 Std.
The written proof identifies the Haar integral with its entire radial series,
uses the identity theorem, and constructs the physical complex link. The
formal argument below handles the radial recurrence and the obstruction to
dividing the actual longitudinal adjoint entry at a zero. All algebraic and
analytic premises imported by these implications are explicit.
-/

namespace AllActiveHaarStar

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The coefficient of s^n in the SU(2) radial factor is 1 / denom n. -/
def denom (n : Nat) : Nat := 4 ^ n * fact n * fact (n + 1)

/-- Cleared coefficients of 4s Ψ'' + 8 Ψ' = Ψ, including the n=0 term. -/
theorem radial_coefficient (n : Nat) :
    denom (n + 1) = 4 * (n + 1) * (n + 2) * denom n := by
  simp only [denom, Nat.pow_succ, fact, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem linear_coefficient_denominator : denom 1 = 8 := rfl

/-- n-fold additive multiple. Avoids any field-specific axiomatization. -/
def copies {K : Type} [Zero K] [Add K] (n : Nat) (x : K) : K :=
  match n with
  | 0 => 0
  | k + 1 => copies k x + x

private theorem copies_zero {K : Type} [Zero K] [Add K] (z : (0 : K) + 0 = 0)
    (n : Nat) : copies n (0 : K) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [copies, ih, z]

/-- At a putative radial zero s*, let d n = Ψ^(n)(s*) and a = 4s*.
Differentiating the radial ODE n times gives the recurrence below.
For nonzero s* in C, multiplication by a has trivial kernel. -/
theorem radial_jet_vanishes {K : Type} [Zero K] [Add K] [Mul K]
    (a : K) (d : Nat → K) (add_zero' : ∀ x : K, x + 0 = x)
    (a_regular : ∀ x : K, a * x = 0 → x = 0)
    (rec : ∀ n, a * d (n + 2) + copies (4 * (n + 2)) (d (n + 1)) = d n)
    (h0 : d 0 = 0) (h1 : d 1 = 0) : ∀ n, d n = 0 := by
  have pairs (n : Nat) : d n = 0 ∧ d (n + 1) = 0 := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, a_regular _ ?_⟩
      have step := rec k
      rw [ih.1, ih.2, copies_zero (add_zero' 0), add_zero'] at step
      exact step
  exact fun n => (pairs n).1

/-- For force in the 0,3 quaternion plane the unnormalised Ad(g)₃₃ entry
N satisfies N + 8 Ψ' = Ψ. Combining it with the actual radial ODE shows
that no finite value q can solve Ψ q = N at a nonzero radial zero.
The nontrivial-jet hypothesis follows analytically from Ψ entire and Ψ(0)=1.
The two kernel assumptions hold in characteristic zero over C. -/
theorem longitudinal_adjoint_cannot_divide {K : Type} [Zero K] [Add K] [Mul K]
    (a n33 : K) (d : Nat → K)
    (add_zero' : ∀ x : K, x + 0 = x) (zero_add' : ∀ x : K, 0 + x = x)
    (zero_mul' : ∀ x : K, 0 * x = 0)
    (a_regular : ∀ x : K, a * x = 0 → x = 0)
    (eight_regular : ∀ x : K, copies 8 x = 0 → x = 0)
    (rec : ∀ n, a * d (n + 2) + copies (4 * (n + 2)) (d (n + 1)) = d n)
    (nontrivial : ∃ n, d n ≠ 0) (h0 : d 0 = 0)
    (adjoint : n33 + copies 8 (d 1) = d 0) : ¬ ∃ q, d 0 * q = n33 := by
  rintro ⟨q, hq⟩
  rw [h0, zero_mul'] at hq
  rw [← hq, zero_add', h0] at adjoint
  obtain ⟨n, hn⟩ := nontrivial
  exact hn (radial_jet_vanishes a d add_zero' a_regular rec h0 (eight_regular _ adjoint) n)

/-- Integral unit-coordinate design ±e_i, multiplied by eight.  These eight
atoms reproduce the Haar averages of constants, linears, and quadratics by
sign and coordinate symmetry; no claim for the exponential at nonzero force. -/
private def designSum (f : Int → Int → Int → Int → Int) : Int :=
  f 1 0 0 0 + f (-1) 0 0 0 + f 0 1 0 0 + f 0 (-1) 0 0 +
  f 0 0 1 0 + f 0 0 (-1) 0 + f 0 0 0 1 + f 0 0 0 (-1)

/-- At zero resultant the raw mixed exponential derivative is
t D²A·g + (t DA·g)(t DA'·g). Here a,b are the signed common-axis
force tangents and c is the scalar acceleration. With eight equally
weighted design points this gives mixed curvature t² ab / 4, independent
of the acceleration. The equality is the integer polynomial identity for
the moment tensor (the written proof applies it over R or C). -/
theorem balanced_mixed_design (t a b c : Int) :
    designSum (fun q0 _ _ q3 =>
      t * c * q0 + (t * a * q3) * (t * b * q3)) =
    2 * (t * a * (t * b)) := by
  simp [designSum, Int.mul_neg, Int.neg_mul]
  omega


/-- Clear the positive cube of the rational denominator d in
360 p(4−u/d), where p(y) is the order-three lower polynomial for
8 Ψ'(-4y). The displayed remainder has nonnegative coefficients. -/
theorem derivative_lower_certificate (d u : Int) :
    360*d*d*d - 120*(4*d-u)*d*d + 15*(4*d-u)*(4*d-u)*d -
        (4*d-u)*(4*d-u)*(4*d-u) =
      56*d*d*d + 48*u*d*d + 3*u*u*d + u*u*u := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
    Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.reduceMul]
  simp only [← Int.mul_assoc]
  omega

/-- Uniform partial-sum margin 56/360 = 7/45 on rational y=m/d in [0,4].
The paired infinite-series tail is nonnegative by the term-ratio argument
in the proof note. -/
theorem derivative_partial_margin (d m : Int) (hd : 0 < d) (hm : m ≤ 4*d) :
    56*d*d*d ≤ 360*d*d*d - 120*m*d*d + 15*m*m*d - m*m*m := by
  let u := 4*d - m
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hd' : 0 ≤ d := by omega
  have h := derivative_lower_certificate d u
  have hmu : 4*d-u = m := by dsimp [u]; omega
  rw [hmu] at h
  have h48 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 48) hu) hd') hd'
  have h3 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 3) hu) hu) hd'
  have h1 := Int.mul_nonneg (Int.mul_nonneg hu hu) hu
  omega

/-- For n≥1 the ratio of consecutive absolute terms of 8 Ψ'(-4y) is
y/[(n+1)(n+3)] ≤ 1/2 at every 0 ≤ y ≤ 4. Denominators cleared. -/
theorem derivative_tail_ratio (n m d : Nat) (hn : 1 ≤ n) (hy : m ≤ 4*d) :
    2*m ≤ (n+1)*(n+3)*d := by
  have h8 : 8 ≤ (n+1)*(n+3) :=
    Nat.mul_le_mul (show 2 ≤ n+1 by omega) (show 4 ≤ n+3 by omega)
  have h := Nat.mul_le_mul_right d h8
  omega


/-- A Gaussian rational with its positive common denominator cleared. The
incident directions and orientation signs are absorbed in these two entries. -/
abbrev GaussianEntry := Int × Int

def wardAdd (a b : GaussianEntry) : GaussianEntry := (a.1 + b.1, a.2 + b.2)

def wardNormSq (a : GaussianEntry) : Int := a.1*a.1 + a.2*a.2

private theorem square_nonnegative (a : Int) : 0 ≤ a*a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem ward_pair (a b : GaussianEntry) :
    wardNormSq (wardAdd a b) ≤ 2*(wardNormSq a + wardNormSq b) := by
  have hre := square_nonnegative (a.1-b.1)
  have him := square_nonnegative (a.2-b.2)
  simp only [wardNormSq, wardAdd, Int.add_mul, Int.mul_add, Int.sub_mul,
    Int.mul_sub, Int.mul_comm] at *
  omega

/-- Sum of the four outgoing and four incoming signed Ward marks, grouped
in pairs only for the arithmetic proof. -/
def wardSum8 (f : Fin 8 → GaussianEntry) : GaussianEntry :=
  wardAdd (wardAdd (wardAdd (f 0) (f 1)) (wardAdd (f 2) (f 3)))
    (wardAdd (wardAdd (f 4) (f 5)) (wardAdd (f 6) (f 7)))

/-- An incident response has modulus at least one eighth of the modulus
of the full Ward response. This includes complex signs and cancellations.
The squared inequality is valid on Gaussian rational data after clearing
any common denominator, with no triangle-bound premise. -/
theorem outward_ward_partner (f : Fin 8 → GaussianEntry) :
    ∃ j : Fin 8, wardNormSq (wardSum8 f) ≤ 64*wardNormSq (f j) := by
  let p := wardAdd
  let a := p (f 0) (f 1)
  let b := p (f 2) (f 3)
  let c := p (f 4) (f 5)
  let d := p (f 6) (f 7)
  have h01 : wardNormSq a ≤ _ := ward_pair (f 0) (f 1)
  have h23 : wardNormSq b ≤ _ := ward_pair (f 2) (f 3)
  have h45 : wardNormSq c ≤ _ := ward_pair (f 4) (f 5)
  have h67 : wardNormSq d ≤ _ := ward_pair (f 6) (f 7)
  have hab := ward_pair a b
  have hcd := ward_pair c d
  have hall : wardNormSq (wardSum8 f) ≤ _ := ward_pair (p a b) (p c d)
  by_cases found : ∃ j : Fin 8, wardNormSq (wardSum8 f) ≤ 64*wardNormSq (f j)
  · exact found
  · have bad (j : Fin 8) : 64*wardNormSq (f j) < wardNormSq (wardSum8 f) := by
      have hn : ¬ wardNormSq (wardSum8 f) ≤ 64*wardNormSq (f j) := fun h => found ⟨j,h⟩
      omega
    have h0 := bad 0
    have h1 := bad 1
    have h2 := bad 2
    have h3 := bad 3
    have h4 := bad 4
    have h5 := bad 5
    have h6 := bad 6
    have h7 := bad 7
    change wardNormSq (wardSum8 f) ≤ 2*(wardNormSq (wardAdd a b) + wardNormSq (wardAdd c d)) at hall
    omega


/-- End vertex of an oriented path, also defined for an empty path. -/
private def pathEnd {Site : Type} (x : Site) : List Site → Site
  | [] => x
  | y :: rest => pathEnd y rest

/-- Parallel transport on a pure-gauge target, acting on an arbitrary fibre.
For an edge x→y the actual adjoint action is frame x after unframe y. -/
private def pathAction {Site Fibre : Type} (frame unframe : Site → Fibre → Fibre)
    (x : Site) : List Site → Fibre → Fibre
  | [], v => v
  | y :: rest, v => frame x (unframe y (pathAction frame unframe y rest v))

/-- Every path used in the calibrated reference (not only tree paths) has
the same endpoint action on the pure-gauge orbit, including the empty path. -/
theorem pure_gauge_path {Site Fibre : Type} (frame unframe : Site → Fibre → Fibre)
    (left : ∀ x v, unframe x (frame x v) = v)
    (right : ∀ x v, frame x (unframe x v) = v)
    (x : Site) (vertices : List Site) (v : Fibre) :
    pathAction frame unframe x vertices v = frame x (unframe (pathEnd x vertices) v) := by
  induction vertices generalizing x with
  | nil => exact (right x v).symm
  | cons y rest ih => simp only [pathAction, pathEnd, ih y, left]

#print axioms pure_gauge_path

#print axioms outward_ward_partner
#print axioms derivative_lower_certificate
#print axioms derivative_partial_margin
#print axioms derivative_tail_ratio
#print axioms radial_coefficient
#print axioms linear_coefficient_denominator
#print axioms radial_jet_vanishes
#print axioms longitudinal_adjoint_cannot_divide
#print axioms balanced_mixed_design

end AllActiveHaarStar
