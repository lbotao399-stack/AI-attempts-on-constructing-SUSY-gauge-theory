import OriginalActualNativeCurvatureChord851
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Literal compact native SU2 normalized fundamental chord as the
Euclidean quaternion distance. This supplies true product triangle
for original Lemma10.1 on all real arrays, not a weak log chart. -/
namespace XuGap.ActualNativeQuaternionChord851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open scoped Matrix BigOperators
noncomputable section

def qvec (u:SU2):EuclideanSpace ℝ (Fin 4):=WithLp.toLp 2 ![(fundamental u 0 0).re,(fundamental u 0 0).im,
  (fundamental u 0 1).re,(fundamental u 0 1).im]

theorem relativeTraceDot (u v:SU2):
    (fundamental (u*v⁻¹) 0 0).re=
      (fundamental u 0 0).re*(fundamental v 0 0).re+(fundamental u 0 0).im*(fundamental v 0 0).im+
      (fundamental u 0 1).re*(fundamental v 0 1).re+(fundamental u 0 1).im*(fundamental v 0 1).im:=by
  rw [fund_mul,fund_inv]
  norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem relativeChordEuclidean (u v:SU2):‖qvec u-qvec v‖=chord (u*v⁻¹):=by
  have hs:=chord_sq (u*v⁻¹)
  rw [relativeTraceDot] at hs
  have hn:‖qvec u-qvec v‖^2=(fundamental u 0 0).re^2+(fundamental u 0 0).im^2+
    (fundamental u 0 1).re^2+(fundamental u 0 1).im^2+
    ((fundamental v 0 0).re^2+(fundamental v 0 0).im^2+(fundamental v 0 1).re^2+(fundamental v 0 1).im^2)-
    2*((fundamental u 0 0).re*(fundamental v 0 0).re+(fundamental u 0 0).im*(fundamental v 0 0).im+
      (fundamental u 0 1).re*(fundamental v 0 1).re+(fundamental u 0 1).im*(fundamental v 0 1).im):=by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
    simp [qvec]
    ring
  have hsq:‖qvec u-qvec v‖^2=chord (u*v⁻¹)^2:=by nlinarith only [hs,hn,physicalUnitNorm u,physicalUnitNorm v]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

theorem chordEuclidean (u:SU2):‖qvec u-qvec 1‖=chord u:=by simpa using relativeChordEuclidean u 1

theorem nativeChordMul (u v:SU2):chord (u*v)≤chord u+chord v:=by
  rw [←chordEuclidean (u*v),←chordEuclidean v,←show ‖qvec (u*v)-qvec v‖=chord u by simpa [mul_assoc] using relativeChordEuclidean (u*v) v]
  simpa only [dist_eq_norm] using dist_triangle (qvec (u*v)) (qvec v) (qvec 1)

end
end XuGap.ActualNativeQuaternionChord851
#print axioms XuGap.ActualNativeQuaternionChord851.relativeTraceDot
#print axioms XuGap.ActualNativeQuaternionChord851.relativeChordEuclidean
#print axioms XuGap.ActualNativeQuaternionChord851.chordEuclidean
#print axioms XuGap.ActualNativeQuaternionChord851.nativeChordMul
