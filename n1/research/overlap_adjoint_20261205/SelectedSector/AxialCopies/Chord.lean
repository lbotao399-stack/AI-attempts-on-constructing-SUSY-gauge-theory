import OriginalActualNativeFrobStokesPrimitive432
import OriginalActualNativeAdjointPathLipschitz851
import OriginalActualNativeLocalGapRow851

/-! Use the physical chord on positive plaquettes. Left and right unitary products preserve the estimate without any factor per visit. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]

open scoped Matrix.Norms.L2Operator

def distance (u v : SU2) := ‖fundamental u - fundamental v‖

theorem left (g u v : SU2) : distance (g*u) (g*v) ≤ distance u v := by
  rw [distance,distance,fund_mul,fund_mul,← mul_sub]
  exact (norm_mul_le _ _).trans (by rw [fund_norm_one,one_mul])

theorem right (g u v : SU2) : distance (u*g) (v*g) ≤ distance u v := by
  rw [distance,distance,fund_mul,fund_mul,← sub_mul]
  exact (norm_mul_le _ _).trans (by rw [fund_norm_one,mul_one])

theorem triangle (u v w : SU2) : distance u w ≤ distance u v + distance v w :=
  by simpa only [distance,dist_eq_norm] using dist_triangle (fundamental u) (fundamental v) (fundamental w)

theorem reverse (u v : SU2) : distance u v = distance v u := norm_sub_rev _ _

theorem relative (u v : SU2) : chord (u*v⁻¹) = distance u v := by
  apply le_antisymm _ (fundamentalRelativeNorm u v)
  have b := right v⁻¹ u v
  rw [mul_inv_cancel,distance,fund_one,norm_sub_rev,fundamentalChordNorm] at b
  exact b

def face (U : Config n) (x : Site n) (j i : Fin 4) :=
  (U (x,j) * U (advance x j,i)) * (U (x,i)*U (advance x i,j))⁻¹

theorem physical (U : Config n) (x : Site n) (j i : Fin 4) :
    fundamental (face U x j i) = plaquette U x j i := by
  simp only [face,fund_mul,fund_inv,star_mul,plaquette,mul_assoc]

theorem interchange (U : Config n) (x : Site n) (j i : Fin 4) :
    distance (U (x,j)*U (advance x j,i)) (U (x,i)*U (advance x i,j)) =
      chord (face U x j i) := (relative _ _).symm

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.distance
#print axioms XuGap.AxialCopies.left
#print axioms XuGap.AxialCopies.right
#print axioms XuGap.AxialCopies.triangle
#print axioms XuGap.AxialCopies.reverse
#print axioms XuGap.AxialCopies.relative
#print axioms XuGap.AxialCopies.face
#print axioms XuGap.AxialCopies.physical
#print axioms XuGap.AxialCopies.interchange
