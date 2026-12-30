import Ordered
/-! The actual spectral product is the input, not an assumed nonzero
denominator. Factors u are squared singular values, one per quartet. -/
set_option autoImplicit false
namespace Majorana1655

variable {R : Type} [Add R] [Sub R] [Mul R] [OfNat R 0] [OfNat R 1]

def lag2 (f : Nat → R) : Nat → R
  | 0 => 0
  | 1 => 0
  | n+2 => f n

def coeff (s : Nat) : List R → Nat → R
  | [], k => unitAt s k
  | u::us, k => u * coeff s us k + (1-u) * lag2 (coeff s us) k

def leading : List R → R
  | [] => 1
  | u::us => u * leading us

variable (L : Laws R)
include L

theorem coeff_gap (s : Nat) (us : List R) (k : Nat)
    (h : k < s ∨ (k%2 ≠ s%2)) : coeff s us k = 0 := by
  induction us generalizing k with
  | nil => exact if_neg (by omega)
  | cons u us ih =>
    have e : lag2 (coeff s us) k = 0 := by
      match k with
      | 0 => rfl
      | 1 => rfl
      | k+2 => exact ih k (by omega)
    rw [coeff, ih k h, e, L.mul_zero, L.mul_zero, L.add_zero]

theorem coeff_first (s : Nat) (us : List R) : coeff s us s = leading us := by
  induction us with
  | nil => exact if_pos rfl
  | cons u us ih =>
    have e : lag2 (coeff s us) s = 0 := by
      cases s with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ k => exact coeff_gap L _ us k (Or.inl (by omega))
    rw [coeff, ih, e, L.mul_zero, L.add_zero, leading]

/-- p,n count complex kernel pairs of each chirality. The integer congruence
is the externally supplied A09 index theorem with parity h. -/
theorem allowed (p n h : Nat) (k : Int) (hh : h ≤ 1)
    (a09 : 2*(p:Int)-2*(n:Int)=4*k+2*(h:Int)) (us : List R) :
    coeff (p+n) us (h+1)=0 ∧
    coeff (p+n) us h = (if p+n=h then leading us else 0) ∧
    (h=1 → coeff (p+n) us 0=0) := by
  refine ⟨coeff_gap L _ _ _ (by omega), ?_, fun _ => coeff_gap L _ _ _ (by omega)⟩
  split
  · next e => rw [← e, coeff_first L]
  · exact coeff_gap L _ _ _ (by omega)

/-- A singular odd vacuum has a well-defined raw linear mass reading. Its
zeroth coefficient obstructs any ordinary polynomial division of a source
which has a nonzero constant term. -/
theorem odd_bridge {d : Nat} (v : Expansion R d) (p n : Nat) (k : Int)
    (a09 : 2*(p:Int)-2*(n:Int)=4*k+2) (us : List R)
    (spec : ∀ i, mass v (unitAt i) = coeff (p+n) us i) :
    mass v (unitAt 0) = 0 ∧ mass v (unitAt 2) = 0 ∧
    saturation v (unitAt 1) = (if p+n=1 then leading us else 0) := by
  obtain ⟨e, f, g⟩ := allowed L p n 1 k (by decide) (by omega) us
  have z := (spec 0).trans (g rfl)
  exact ⟨z, (spec 2).trans e, ((odd_vacuum L v z).symm.trans (spec 1)).trans f⟩

omit [OfNat R 1] in
theorem pole_obstruction (f0 z0 : R) (sat : f0 ≠ 0) (odd : z0 = 0) :
    ¬ ∃ q0 : R, f0=q0*z0 := by
  rintro ⟨q, e⟩
  rw [odd, L.mul_zero] at e
  exact sat e

end Majorana1655
