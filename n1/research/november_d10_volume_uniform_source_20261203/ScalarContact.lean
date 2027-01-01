import Std

/-! Finite contact subtraction for arbitrary joint tests of a symmetric kernel.
The two ordered sums below range over all sites independently. -/

namespace D10.ScalarContact

open Std Lean.Grind

variable {R ι : Type} [CommRing R]

def total (f : ι → R) : List ι → R
  | [] => 0
  | i :: tail => f i + total f tail

private theorem total_congr (xs : List ι) {f g : ι → R} (h : ∀ i, f i = g i) :
    total f xs = total g xs := by
  have e := funext h
  rw [e]

private theorem total_zero (xs : List ι) : total (fun _ => (0 : R)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total, ih]; grind only

private theorem total_add (xs : List ι) (f g : ι → R) :
    total (fun i => f i + g i) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp only [total]; grind only
  | cons i xs ih => simp only [total, ih]; grind only

private theorem total_four (xs : List ι) (a b c d : ι → R) :
    total (fun i => a i + b i - c i - d i) xs =
    total a xs + total b xs - total c xs - total d xs := by
  induction xs with
  | nil => simp only [total]; grind only
  | cons i xs ih => simp only [total, ih]; grind only

private theorem total_scale (xs : List ι) (f : ι → R) (c : R) :
    total (fun i => f i * c) xs = total f xs * c := by
  induction xs with
  | nil => simp only [total]; grind only
  | cons i xs ih => simp only [total, ih]; grind only

private theorem exchange (xs ys : List ι) (a : ι → ι → R) :
    total (fun i => total (a i) ys) xs = total (fun j => total (fun i => a i j) xs) ys := by
  induction xs with
  | nil => simpa only [total] using (total_zero ys).symm
  | cons i xs ih =>
    simp only [total, total_add, ih]

def paired (xs : List ι) (K F : ι → ι → R) : R :=
  total (fun i => total (fun j => K i j * F i j) xs) xs

private theorem paired_swap (xs : List ι) (K F : ι → ι → R) (hs : ∀ i j, K i j = K j i) :
    paired xs K (fun i j => F j i) = paired xs K F := by
  unfold paired
  rw [exchange]
  apply total_congr xs
  intro i
  apply total_congr xs
  intro j
  rw [hs j i]

private theorem paired_diag (xs : List ι) (K : ι → ι → R) (u : ι → R) (row : R)
    (hr : ∀ i, total (K i) xs = row) :
    paired xs K (fun i _ => u i) = total u xs * row := by
  unfold paired
  rw [← total_scale xs u row]
  apply total_congr xs
  intro i
  rw [total_scale, hr]
  grind only

private theorem paired_four (xs : List ι) (K a b c d : ι → ι → R) :
    paired xs K (fun i j => a i j + b i j - c i j - d i j) =
    paired xs K a + paired xs K b - paired xs K c - paired xs K d := by
  unfold paired
  rw [← total_four]
  apply total_congr xs
  intro i
  rw [← total_four]
  apply total_congr xs
  intro j
  grind only

/-- Twice the residual of the original finite kernel against an arbitrary
joint test equals the full mixed four-value difference. No positivity of
kernel entries, symmetry of the test, or invertibility of 2 is required. -/
theorem finite_contact_subtraction (xs : List ι) (K F : ι → ι → R) (r row : R)
    (hs : ∀ i j, K i j = K j i) (hr : ∀ i, total (K i) xs = row) :
    2 * (r * total (fun i => F i i) xs - paired xs K F -
        (r - row) * total (fun i => F i i) xs) =
      paired xs K (fun i j => F i i + F j j - F i j - F j i) := by
  have hleft := paired_diag xs K (fun i => F i i) row hr
  have hright := paired_swap xs K (fun i _ => F i i) hs
  have htest := paired_swap xs K F hs
  have hfour := paired_four xs K (fun i _ => F i i) (fun _ j => F j j) F (fun i j => F j i)
  rw [hfour, hright, hleft, htest]
  grind only

section Quadratic

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The residual at hole probabilities 0, 1/2, 1 obstructs subtracting any
affine profile from c*p². The middle residual is scaled by four so this
statement does not require a field or division. -/
theorem quadratic_contact_price (c u v e : R)
    (atZero : -u ≤ e) (atOne : c - u - v ≤ e)
    (atHalf : -(4 * e) ≤ c - 4*u - 2*v) : c ≤ 8 * e := by
  grind only

/-- For c=8, the residual after subtracting 8*p-1 has sup norm one on the
unit interval. The values at 0 and 1 are one, giving sharpness over ℝ. -/
theorem quadratic_contact_attainment (p : R) (lo : 0 ≤ p) (hi : p ≤ 1) :
    -1 ≤ 8*p^2 - 8*p + 1 ∧ 8*p^2 - 8*p + 1 ≤ 1 := by
  have hs := OrderedRing.sq_nonneg (a := 2*p-1)
  have hprod := OrderedRing.mul_nonneg lo (show 0 ≤ 1-p by grind only)
  constructor <;> grind only

end Quadratic

#print axioms finite_contact_subtraction
#print axioms quadratic_contact_price
#print axioms quadratic_contact_attainment

end D10.ScalarContact
