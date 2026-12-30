import Jets
import PinnedContact

/-! Finite source-declaration specialization, including the linear
coefficient, with no abstract calculus among the hypotheses. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Actual1655.Slice
open scoped Matrix
namespace Contact1655
variable {b : ℕ}

theorem actual_read (S : Folded b) (s : Sᵀ * K b = K b * S)
    (u v : ℂ) (V W : Rows (Slots b)) :
    Reading Jet (layout b) (C b * halfDirac (G b) S) (C b)
      (dualRows (-(C b)) u V) (ordinaryRows v W) (portSource S u v V W) :=
  port_read polynomialCalculus S s u v V W

theorem actual_linear (S : Folded b) (s : Sᵀ * K b = K b * S)
    (u v : ℂ) (uv : u*v = 1) (V W : Rows (Slots b)) (len : V.length = W.length) :
    Jet (portSource S u v V W)
      (minor (dualRows (-(C b)) 1 V) W *
        dOrd (layout b) (C b * halfDirac (G b) S) (C b) []) :=
  scaled_balance (actual_read S s u v V W) uv len

theorem actual_odd (S : Folded b) (s : Sᵀ * K b = K b * S)
    (u v : ℂ) (uv : u*v = 1) (V W : Rows (Slots b)) (len : V.length = W.length)
    (zero : portRaw S 0 [] = 0) :
    portSource S u v V W 0 = 0 ∧
    Jet (portSource S u v V W)
      (minor (dualRows (-(C b)) 1 V) W *
        Majorana1655.saturation
          (Majorana1655.numerator false (C b * halfDirac (G b) S) (C b) (6*b) []
            (layout b).slots) (Majorana1655.unitAt 1)) := by
  rw [port_field,at0] at zero
  have h := (actual_read S s u v V W).odd
    (by simp [dualRows,ordinaryRows,len]) (6*b) (by rw [Fintype.card_fin]; omega) zero
  rwa [minor_physical _ _ _ uv] at h


/-- The explicit polynomial evaluated in original source order. -/
theorem actual_polynomial (S : Folded b) (s : Sᵀ * K b = K b * S)
    (u v : ℂ) (V W : Rows (Slots b)) (m : ℂ) :
    (fullP (layout b) (C b * halfDirac (G b) S) (C b)
      (dualRows (-(C b)) u V) (ordinaryRows v W)).eval m = portSource S u v V W m := by
  have c : (C b)ᵀ = -(C b) := by rw [pairing_match]; exact blockCharge_skew _ _
  rw [fullP_eval _ _ _ (port_skew S s) c,identity16 _ (affine_skew _ _ (port_skew S s) c m),
    (actual_read S s u v V W).allMass m]
  rfl

end Contact1655
