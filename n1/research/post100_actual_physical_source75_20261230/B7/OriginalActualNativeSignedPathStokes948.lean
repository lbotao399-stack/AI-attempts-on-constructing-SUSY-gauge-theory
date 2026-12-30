import OriginalActualNativeNonabelianPathStokes948
import OriginalActualNativeSignedRootedPredictor851

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped Matrix BigOperators
namespace XuGap.ActualNativeSignedPathStokes948
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeNonabelianPathStokes948
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

theorem chord_symm (u v : SU2) : chord u v=chord v u := by
  unfold chord
  exact norm_sub_rev _ _

theorem chord_inv (u v : SU2) : chord u⁻¹ v⁻¹=chord u v := by
  have h := chord_left u⁻¹ v⁻¹ u
  rw [mul_inv_cancel] at h
  have h' := chord_right 1 (u*v⁻¹) v
  rw [one_mul, mul_assoc, inv_mul_cancel, mul_one] at h'
  rw [← h, ← h', chord_symm]

/-- The rotated mixed elementary square: exact biunitary chord. -/
theorem square_mixed_left (a b c d : SU2) :
    chord (a⁻¹*d) (b*c⁻¹) = chord (a*b) (d*c) := by
  have h := chord_left (a⁻¹*d) (b*c⁻¹) a
  rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc a b c⁻¹] at h
  have h' := chord_right d ((a*b)*c⁻¹) c
  rw [mul_assoc, inv_mul_cancel, mul_one] at h'
  rw [← h, ← h', chord_symm]

theorem square_mixed_right (a b c d : SU2) :
    chord (c*b⁻¹) (d⁻¹*a) = chord (a*b) (d*c) := by
  rw [chord_symm]
  exact (square_mixed_left d c b a).trans (chord_symm _ _)

theorem square_reverse (a b c d : SU2) :
    chord (c⁻¹*d⁻¹) (b⁻¹*a⁻¹) = chord (a*b) (d*c) := by
  rw [← mul_inv_rev, ← mul_inv_rev, chord_inv, chord_symm]

variable {n : ℕ} [NeZero n]

theorem advance_retreat_comm (x : Site n) (j i : Fin 4) :
    advance (retreat x j) i = retreat (advance x i) j := by
  fin_cases j <;> fin_cases i <;> simp [advance, retreat]

theorem retreat_comm (x : Site n) (j i : Fin 4) :
    retreat (retreat x j) i = retreat (retreat x i) j := by
  fin_cases j <;> fin_cases i <;> simp [retreat]

theorem signed_step_comm (x : Site n) (s t : Step) :
    stepEnd (stepEnd x s) t=stepEnd (stepEnd x t) s := by
  rcases s with j|j <;> rcases t with i|i
  · exact ActualNativeAdditiveAxialCurl851.advance_comm x j i
  · exact (advance_retreat_comm x i j).symm
  · exact advance_retreat_comm x j i
  · exact retreat_comm x j i

/-- Actual native signed SU2 link. Reverse steps use the preceding
stored positive link and its own exact inverse. -/
def stepUnit (U : Config n) (x : Site n) : Step → SU2
  | .inl j => U (x,j)
  | .inr j => (U (retreat x j,j))⁻¹

def squarePrice (U : Config n) (x : Site n) : Step → Step → ℝ
  | .inl j, .inl i => ‖plaquette U x j i-1‖
  | .inr j, .inl i => ‖plaquette U (retreat x j) j i-1‖
  | .inl j, .inr i => ‖plaquette U (retreat x i) j i-1‖
  | .inr j, .inr i => ‖plaquette U (retreat (retreat x j) i) j i-1‖

/-- Actual four orientations of an elementary signed square all use the
literal positive plaquette at the lower lifted corner. -/
theorem elementary_signed_chord (U : Config n) (x : Site n) (s t : Step) :
    chord (stepUnit U x s*stepUnit U (stepEnd x s) t)
      (stepUnit U x t*stepUnit U (stepEnd x t) s)=squarePrice U x s t := by
  rcases s with j|j <;> rcases t with i|i
  · exact elementary_chord U x j i
  · let z := retreat x i
    have hz := elementary_chord U z j i
    have h := (square_mixed_right (U (z,j)) (U (advance z j,i))
      (U (advance z i,j)) (U (z,i))).trans hz
    simpa only [stepUnit, stepEnd, squarePrice, z, advance_retreat, advance_retreat_comm] using h
  · let z := retreat x j
    have hz := elementary_chord U z j i
    have h := (square_mixed_left (U (z,j)) (U (advance z j,i))
      (U (advance z i,j)) (U (z,i))).trans hz
    simpa only [stepUnit, stepEnd, squarePrice, z, advance_retreat, advance_retreat_comm] using h
  · let z := retreat (retreat x j) i
    have hA : advance z j = retreat x i := by
      dsimp [z]
      rw [retreat_comm x j i, advance_retreat]
    have hB : advance z i = retreat x j := advance_retreat _ _
    have hz := elementary_chord U z j i
    have h := (square_reverse (U (z,j)) (U (advance z j,i))
      (U (advance z i,j)) (U (z,i))).trans hz
    rw [hA,hB] at h
    have he : retreat (retreat x i) j=z := retreat_comm x i j
    simpa only [stepUnit, stepEnd, squarePrice, he, z] using h

def signedTransport (U : Config n) (x : Site n) : List Step → SU2
  | [] => 1
  | s::p => stepUnit U x s*signedTransport U (stepEnd x s) p

def signedSquarePrice (U : Config n) (x : Site n) (s : Step) : List Step → ℝ
  | [] => 0
  | t::p => squarePrice U x s t + signedSquarePrice U (stepEnd x t) s p

theorem signedStokesChord (U : Config n) (x : Site n) (s : Step) (p : List Step) :
    chord (stepUnit U x s*signedTransport U (stepEnd x s) p)
      (signedTransport U x p*stepUnit U (endSigned x p) s) ≤ signedSquarePrice U x s p := by
  induction p generalizing x with
  | nil => simp [signedTransport, endSigned, signedSquarePrice, chord]
  | cons t p ih =>
    simp only [signedTransport, endSigned, signedSquarePrice]
    rw [signed_step_comm x s t]
    rw [← mul_assoc, mul_assoc (stepUnit U x t) (signedTransport U (stepEnd x t) p)]
    calc
      _ ≤ chord ((stepUnit U x s*stepUnit U (stepEnd x s) t)
          *signedTransport U (stepEnd (stepEnd x t) s) p)
          ((stepUnit U x t*stepUnit U (stepEnd x t) s)
          *signedTransport U (stepEnd (stepEnd x t) s) p)
          + chord ((stepUnit U x t*stepUnit U (stepEnd x t) s)
          *signedTransport U (stepEnd (stepEnd x t) s) p)
          (stepUnit U x t*(signedTransport U (stepEnd x t) p*stepUnit U (endSigned (stepEnd x t) p) s)) :=
        chord_triangle _ _ _
      _ = squarePrice U x s t + chord (stepUnit U (stepEnd x t) s*
           signedTransport U (stepEnd (stepEnd x t) s) p)
           (signedTransport U (stepEnd x t) p*stepUnit U (endSigned (stepEnd x t) p) s) := by
        rw [chord_right, elementary_signed_chord, mul_assoc (stepUnit U x t), chord_left]
      _ ≤ _ := add_le_add_left (ih (stepEnd x t)) _

end
end XuGap.ActualNativeSignedPathStokes948
#print axioms XuGap.ActualNativeSignedPathStokes948.signed_step_comm
#print axioms XuGap.ActualNativeSignedPathStokes948.elementary_signed_chord
#print axioms XuGap.ActualNativeSignedPathStokes948.signedStokesChord
