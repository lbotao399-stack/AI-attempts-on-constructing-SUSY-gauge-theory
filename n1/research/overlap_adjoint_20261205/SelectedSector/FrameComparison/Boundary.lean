import FrameComparison.Bond

/-! Compare the two positive paths to the far corner of a coarse face. Each of the four physical keys occurs with its own boundary multiplicity. -/
namespace XuGap.FrameComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeCurvatureChord851 (chord)
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851 (chordInv chordConj)
open AxialCopies (distance relative left_iso right_iso distance_one)
open scoped InnerProductSpace

open ActualU1GaugeAdmissionU01 (plaquetteGroup)
variable {m : ℕ} [NeZero m]

theorem product (u v s t : SU2) : distance (u*v) (s*t) ≤ distance u s + distance v t := by
  have h := AxialCopies.triangle (u*v) (s*v) (s*t)
  rw [right_iso,left_iso] at h
  exact h

theorem invert (u v : SU2) : distance u⁻¹ v⁻¹ = distance u v := by
  rw [← relative,inv_inv,AxialCopies.cyclic,relative,AxialCopies.reverse]

def boundary (f : Link m → ℝ) (x : Site m) (i j : Fin 4) :=
  (f (x,i) + f (advance x i,j)) + (f (x,j) + f (advance x j,i))

def difference (P Q : Config m) (e : Link m) := distance (P e) (Q e)

theorem face (P : Config m) (x : Site m) (i j : Fin 4) :
    chord (plaquetteGroup P x i j) =
    distance (P (x,i) * P (advance x i,j)) (P (x,j) * P (advance x j,i)) := by
  rw [← relative,mul_inv_rev,← mul_assoc,plaquetteGroup]

theorem path (x y u v : SU2) : distance x y ≤
    (distance x u + distance y v) + distance u v := by
  have a := AxialCopies.triangle x u y
  have b := AxialCopies.triangle u v y
  rw [AxialCopies.reverse v y] at b
  linarith

theorem two_paths (P Q : Config m) (x : Site m) (i j : Fin 4) :
    chord (plaquetteGroup P x i j) ≤
      boundary (difference P Q) x i j + chord (plaquetteGroup Q x i j) := by
  rw [face,face]
  exact (path _ _ _ _).trans (add_le_add (add_le_add
    (product _ _ _ _) (product _ _ _ _)) le_rfl)

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.product
#print axioms XuGap.FrameComparison.invert
#print axioms XuGap.FrameComparison.boundary
#print axioms XuGap.FrameComparison.difference
#print axioms XuGap.FrameComparison.face
#print axioms XuGap.FrameComparison.path
#print axioms XuGap.FrameComparison.two_paths
