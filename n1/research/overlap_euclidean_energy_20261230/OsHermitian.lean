import OsForm

/-!
# Hermitian symmetry follows from real quadratic forms
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W : Type} {K : W → W → ℂ}

theorem hermitian (p : Positive K) (u v : W →₀ ℂ) :
    conj (form K u v) = form K v u := by
  have e (x y : W →₀ ℂ) : (form K x y).im + (form K y x).im = 0 := by
    have t := (positive K p (x+y)).1
    rw [add_left,add_right,add_right] at t
    simp only [Complex.add_im,(positive K p x).1,(positive K p y).1,add_zero,zero_add] at t
    exact t
  have a := e u v
  have b := e u (Complex.I • v)
  rw [smul_right,smul_left,Complex.conj_I,neg_mul,Complex.neg_im,
    Complex.I_mul_im,Complex.I_mul_im] at b
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

theorem reverse (p : Positive K) (a b : W) : conj (K a b) = K b a := by
  simpa only [on_atoms] using hermitian p (atom a) (atom b)

def core (p : Positive K) : PreInnerProductSpace.Core ℂ (W →₀ ℂ) where
  inner := form K
  conj_inner_symm u v := hermitian p v u
  re_inner_nonneg u := (positive K p u).2
  add_left := add_left K
  smul_left := smul_left K

#print axioms OsReflection.hermitian
#print axioms OsReflection.reverse
#print axioms OsReflection.core
end OsReflection
