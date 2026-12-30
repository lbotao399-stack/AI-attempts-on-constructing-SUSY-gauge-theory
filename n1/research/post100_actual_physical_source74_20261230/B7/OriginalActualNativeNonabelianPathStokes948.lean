import OriginalActualNativeAdditiveAxialCurl851
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped Matrix BigOperators
namespace XuGap.ActualNativeNonabelianPathStokes948
open ActualFiniteSU2OverlapU01
open ActualNativeAdditiveAxialCurl851

noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

/-- Exact Frobenius chord, with genuine unitary left/right invariance:
no exponential loss per elementary transport. -/
theorem frob_trace (A : Mat2) :
    ‖A‖ = Real.sqrt ((Matrix.trace (Aᴴ*A)).re) := by
  rw [Matrix.frobenius_norm_def]
  rw [← Real.sqrt_eq_rpow]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  simp only [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem fundamental_mul (u v : SU2) : fundamental (u*v)=fundamental u*fundamental v := rfl

theorem fundamental_inv (u : SU2) : fundamental u⁻¹=(fundamental u)ᴴ := rfl

theorem fundamental_star_mul (u : SU2) : (fundamental u)ᴴ*fundamental u=1 := u.val.property.1
theorem fundamental_mul_star (u : SU2) : fundamental u*(fundamental u)ᴴ=1 := u.val.property.2

theorem frob_left (u : SU2) (A : Mat2) : ‖fundamental u*A‖=‖A‖ := by
  rw [frob_trace, frob_trace, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc Aᴴ (fundamental u)ᴴ (fundamental u*A),
    ← Matrix.mul_assoc (fundamental u)ᴴ (fundamental u) A,
    fundamental_star_mul, Matrix.one_mul]

theorem frob_right (u : SU2) (A : Mat2) : ‖A*fundamental u‖=‖A‖ := by
  rw [frob_trace, frob_trace, Matrix.conjTranspose_mul,
    Matrix.mul_assoc (fundamental u)ᴴ Aᴴ (A*fundamental u),
    ← Matrix.mul_assoc Aᴴ A (fundamental u),
    Matrix.trace_mul_comm (fundamental u)ᴴ ((Aᴴ*A)*fundamental u),
    Matrix.mul_assoc, fundamental_mul_star, Matrix.mul_one]

def chord (u v : SU2) : ℝ := ‖fundamental u-fundamental v‖

theorem chord_left (u v w : SU2) : chord (w*u) (w*v)=chord u v := by
  unfold chord
  rw [fundamental_mul, fundamental_mul, ← Matrix.mul_sub, frob_left]

theorem chord_right (u v w : SU2) : chord (u*w) (v*w)=chord u v := by
  unfold chord
  rw [fundamental_mul, fundamental_mul, ← Matrix.sub_mul, frob_right]

theorem chord_triangle (u v w : SU2) : chord u w ≤ chord u v + chord v w := by
  unfold chord
  rw [show fundamental u-fundamental w =
    (fundamental u-fundamental v)+(fundamental v-fundamental w) by abel]
  exact norm_add_le _ _

theorem chord_mul_le (u v a b : SU2) :
    chord (u*a) (v*b) ≤ chord u v + chord a b := by
  have h := chord_triangle (u*a) (v*a) (v*b)
  rw [chord_right, chord_left] at h
  exact h

variable {n : ℕ} [NeZero n]

/-- Literal native group transport along positive ordered steps. -/
def transport (U : Config n) (x : Site n) : List (Fin 4) → SU2
  | [] => 1
  | j::p => U (x,j)*transport U (advance x j) p

theorem elementary_chord (U : Config n) (x : Site n) (j i : Fin 4) :
    chord (U (x,j)*U (advance x j,i)) (U (x,i)*U (advance x i,j)) =
      ‖plaquette U x j i-1‖ := by
  have h := chord_right (U (x,j)*U (advance x j,i))
    (U (x,i)*U (advance x i,j)) (U (x,i)*U (advance x i,j))⁻¹
  rw [mul_inv_cancel] at h
  rw [← h]
  unfold chord
  rw [fundamental_mul, fundamental_inv, fundamental_mul, fundamental_mul,
    Matrix.conjTranspose_mul]
  simp only [plaquette, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
    show fundamental (1:SU2) = 1 from rfl]

def pathPlaquettePrice (U : Config n) (x : Site n) (j : Fin 4) : List (Fin 4) → ℝ
  | [] => 0
  | i::p => ‖plaquette U x j i-1‖ + pathPlaquettePrice U (advance x i) j p

/-- Exact native nonabelian bubble move, with each actual elementary
plaquette read retained at its real lifted anchor and no volume cost. -/
theorem pathStokesChord (U : Config n) (x : Site n) (j : Fin 4)
    (p : List (Fin 4)) :
    chord (U (x,j)*transport U (advance x j) p)
      (transport U x p*U (pathEnd x p,j)) ≤ pathPlaquettePrice U x j p := by
  induction p generalizing x with
  | nil => simp [transport, pathEnd, pathPlaquettePrice, chord]
  | cons i p ih =>
    simp only [transport, pathEnd, pathPlaquettePrice]
    rw [advance_comm x j i]
    rw [← mul_assoc, mul_assoc (U (x,i)) (transport U (advance x i) p)]
    calc
      _ ≤ chord (U (x,j)*U (advance x j,i)) (U (x,i)*U (advance x i,j)) +
          chord (transport U (advance (advance x i) j) p)
            ((U (advance x i,j))⁻¹ * (transport U (advance x i) p*U (pathEnd (advance x i) p,j))) := by
        have h := chord_mul_le (U (x,j)*U (advance x j,i))
          (U (x,i)*U (advance x i,j)) (transport U (advance (advance x i) j) p)
          ((U (advance x i,j))⁻¹ * (transport U (advance x i) p*U (pathEnd (advance x i) p,j)))
        rw [mul_assoc (U (x,i)), ← mul_assoc (U (advance x i,j)),
          mul_inv_cancel, one_mul] at h
        exact h
      _ ≤ _ := by
        rw [elementary_chord]
        have h := chord_left (transport U (advance (advance x i) j) p)
          ((U (advance x i,j))⁻¹ * (transport U (advance x i) p*U (pathEnd (advance x i) p,j)))
          (U (advance x i,j))
        rw [← mul_assoc, mul_inv_cancel, one_mul] at h
        rw [← h]
        exact add_le_add_left (ih (advance x i)) _

end
end XuGap.ActualNativeNonabelianPathStokes948
#print axioms XuGap.ActualNativeNonabelianPathStokes948.frob_trace
#print axioms XuGap.ActualNativeNonabelianPathStokes948.frob_left
#print axioms XuGap.ActualNativeNonabelianPathStokes948.frob_right
#print axioms XuGap.ActualNativeNonabelianPathStokes948.elementary_chord
#print axioms XuGap.ActualNativeNonabelianPathStokes948.pathStokesChord
