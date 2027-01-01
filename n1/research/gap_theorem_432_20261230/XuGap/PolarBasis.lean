import XuGap.PolarCover
import XuGap.TwoCircles

/-!
# Interpolation in the original Weyl coordinates
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def poleLeft (z : ℂ) : WeylPair →ₗ[ℂ] ℂ where
  toFun x := (x 0 + z*x 1)/(1+conj z*z)
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def poleRight (z : ℂ) : WeylPair →ₗ[ℂ] ℂ where
  toFun x := (x 1 - conj z*x 0)/(1+conj z*z)
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem pole_coordinates (z : ℂ) (x : WeylPair) :
    poleLeft z x • conj (spinLine z) + poleRight z x • conj (spinOther z) = x := by
  have h := spin_nonzero z
  have h' : 1 + z * conj z ≠ 0 := by rwa [mul_comm z]
  ext i
  fin_cases i <;> simp [poleLeft,poleRight,spinLine,spinOther] <;> field_simp <;> ring

theorem pole_components (z : ℂ) :
    poleLeft z (conj (spinLine z)) = 1 ∧ poleRight z (conj (spinLine z)) = 0 ∧
    poleLeft z (conj (spinOther z)) = 0 ∧ poleRight z (conj (spinOther z)) = 1 := by
  simp [poleLeft,poleRight,spinLine,spinOther,spin_nonzero,mul_comm z]

theorem conjugate_circle (z a : ℂ) : conj (circleSpin z a) =
    conj (spinLine z) + conj a • conj (spinOther z) := by
  ext i
  simp [circleSpin]

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

def onRay (A : SpinForm Y) (u : WeylPair) := A u (conj u) (conj u)

theorem PolarFrame.determines (F : PolarFrame) (A : SpinForm Y)
    (n : onRay A (spinLine F.z) = 0)
    (s : onRay A (spinOther F.z) = 0)
    (p : onRay A (circleSpin F.z F.t) = 0)
    (q : onRay A (circleSpin F.z (-↑F.t)) = 0)
    (r : onRay A (circleSpin F.z (Complex.I*F.t)) = 0)
    (h : onRay A (circleSpin F.z (-(Complex.I*F.t))) = 0) :
    ∀ u z : WeylPair, A u z z = 0 := by
  have ht : (F.t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr F.positive.ne'
  simp only [onRay,conjugate_circle,map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,
    neg_mul,neg_neg] at p q r h
  have e := two_lines A _ _ _ _ _ _ ht (mul_ne_zero Complex.I_ne_zero ht) n s p q r h
  intro u z
  obtain ⟨x,y,hu⟩ : ∃ x y : ℂ, x • spinLine F.z + y • spinOther F.z = u := by
    have u' := congrArg (conj : WeylPair → WeylPair) (pole_coordinates F.z (conj u))
    refine ⟨conj (poleLeft F.z (conj u)),conj (poleRight F.z (conj u)),?_⟩
    ext i
    simpa [mul_comm] using congrFun u' i
  simpa only [hu,pole_coordinates] using e x y (poleLeft F.z z) (poleRight F.z z)

end XuGap
