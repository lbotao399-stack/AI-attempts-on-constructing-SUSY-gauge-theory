import Client
import PFSlice

/-! Obtain a callback from the original pinned put, coupl, spin and
pairing declarations. This module is compiled in the finite mode only. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Actual1655.Slice YM.CF YM.CF.Fock
open scoped Matrix
namespace Contact1655
variable {b : ℕ}

/-- The callback uses the actual matrix powers, with all source rows in
field order before the single exterior source conversion in physical. -/
def portRaw (S : Folded b) (m : ℂ) (rs : Rows (Slots b)) :=
  insertRows put false (raw coupl (chargedMass (K b) (G b) S m)) rs Finset.univ

theorem port_field (S : Folded b) (m : ℂ) (rs : Rows (Slots b)) :
    portRaw S m rs =
      ordinary (affine (C b * halfDirac (G b) S) (C b) m) rs := by
  rw [portRaw,rows_eq put pinned_put,raw_eq put coupl pinned_put pinned_coupl,
    ordinary,affine_charge]

theorem port_skew (S : Folded b) (s : Sᵀ * K b = K b * S) :
    (C b * halfDirac (G b) S)ᵀ = -(C b * halfDirac (G b) S) :=
  majoranaHalfSkew (flat_skew b spin_skew pair_symm)
    (flat_grade b _ grade_inter) s (flat_square b grade_square)

theorem port_inverse (b : ℕ) : -(C b) * C b = 1 := by
  rw [pairing_match]
  exact inverse_charge b

def portSource (S : Folded b) (u v : ℂ) (V W : Rows (Slots b)) (m : ℂ) :=
  physical (halfDirac (G b) S) (-(C b)) u v m V W (portRaw S m)

/-- All slots, positive exponent, arbitrary row counts, conditional only
on the finite intertwiner and a calculus which is discharged in Concrete. -/
theorem port_read {J : (ℂ → ℂ) → ℂ → Prop} (L : Calculus J)
    (S : Folded b) (s : Sᵀ * K b = K b * S) (u v : ℂ) (V W : Rows (Slots b)) :
    Reading J (layout b) (C b * halfDirac (G b) S) (C b)
      (dualRows (-(C b)) u V) (ordinaryRows v W) (portSource S u v V W) :=
  callback L (layout b) (C b) _ (port_inverse b) (port_skew S s)
    (by rw [pairing_match]; exact blockCharge_skew _ _) (portRaw S) (port_field S)
    u v V W

theorem port_orientation (n : ℕ) (S : Folded ((2*n)^4)) (u v : ℂ) :
    portSource S u v [] [] 1 = 1 := by
  change (-1:ℂ)^((0+0).choose 2) * portRaw S 1 [] = 1
  simpa [portRaw,insertRows] using pinned_top n S

end Contact1655
