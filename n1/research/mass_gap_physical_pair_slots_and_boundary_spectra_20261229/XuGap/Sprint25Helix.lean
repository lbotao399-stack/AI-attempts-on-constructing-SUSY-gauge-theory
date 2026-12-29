import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Local algebra in the q=0 charged helical pair at p=0. The phase splitting
calculation uses the first derivative in d = 1 - cos u, so s² = 2d - d².
The Fourier reduction and polar decomposition are in SINGLE-LINK.md.
-/
namespace XuGap.Sprint25.Helix
open Complex Matrix
noncomputable section

def centralPair (d s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(d:ℂ) - 1, I * s; I * s, (d:ℂ) - I]

theorem central_det (d s : ℝ) (hs : s^2 = 2*d-d^2) :
    (centralPair d s).det = I + (1-I) * (d:ℂ) := by
  apply Complex.ext <;> simp [centralPair, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem central_norm (d s : ℝ) (hs : s^2 = 2*d-d^2) :
    Matrix.trace ((centralPair d s)ᴴ * centralPair d s) = 2 + 2*(d:ℂ) := by
  apply Complex.ext <;> simp [centralPair, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  nlinarith

def radius (d : ℝ) := Real.sqrt ((1-d)*(1-d) + d*d)
def scale (d : ℝ) := Real.sqrt (2 + 2*d + 2*radius d)
def phase (d : ℝ) := (I + (1-I)*(d:ℂ)) / (radius d : ℂ)
def pairTrace (d : ℝ) := -1-I+2*(d:ℂ)

/-- det(1+T) from the polar determinant and trace formula. -/
def defect (d : ℝ) :=
  1 + phase d + (pairTrace d + phase d * star (pairTrace d)) / (scale d : ℂ)

theorem radius_deriv : HasDerivAt radius (-1) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have a := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub h
  convert (((a.mul a).add (h.mul h)).sqrt (by norm_num)) using 1
  norm_num

theorem scale_deriv : HasDerivAt scale 0 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have h0 : radius 0 = 1 := by norm_num [radius]
  have c := hasDerivAt_const (0:ℝ) (2:ℝ)
  convert ((c.add (c.mul h)).add (c.mul radius_deriv)).sqrt (by norm_num [h0]) using 1
  norm_num [h0]

theorem phase_deriv : HasDerivAt phase 1 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have a := (hasDerivAt_const (0:ℝ) I).add ((hasDerivAt_const (0:ℝ) (1-I)).mul h)
  convert a.div radius_deriv.ofReal_comp (by norm_num [radius]) using 1
  norm_num [radius]

theorem defect_deriv : HasDerivAt defect (3*(1+I)/2) 0 := by
  have h0 : scale 0 = 2 := by
    norm_num [scale, radius]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hw : phase 0 = I := by norm_num [phase, radius]
  have ht : HasDerivAt pairTrace 2 0 := by
    convert (hasDerivAt_const (0:ℝ) (-1-I)).add
      ((hasDerivAt_const (0:ℝ) (2:ℂ)).mul (hasDerivAt_id' (0:ℝ)).ofReal_comp) using 1
    norm_num
  have hc : HasDerivAt (fun d => star (pairTrace d)) 2 0 := by
    have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 ht
    change HasDerivAt (fun d => star (pairTrace d)) (star (2:ℂ)) 0 at h
    simpa using h
  have hn := ht.add (phase_deriv.mul hc)
  convert ((hasDerivAt_const (0:ℝ) (1:ℂ)).add phase_deriv).add
    (hn.div scale_deriv.ofReal_comp (by norm_num [h0])) using 1
  norm_num [h0, hw, pairTrace, Complex.star_def]
  ring

end
end XuGap.Sprint25.Helix
#print axioms XuGap.Sprint25.Helix.central_det
#print axioms XuGap.Sprint25.Helix.central_norm
#print axioms XuGap.Sprint25.Helix.radius_deriv
#print axioms XuGap.Sprint25.Helix.scale_deriv
#print axioms XuGap.Sprint25.Helix.phase_deriv
#print axioms XuGap.Sprint25.Helix.defect_deriv
