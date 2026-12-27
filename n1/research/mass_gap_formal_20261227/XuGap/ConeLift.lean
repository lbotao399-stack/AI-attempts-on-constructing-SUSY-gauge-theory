import XuGap.ConeSymbol

/-!
# Actual unit determinant null rotations with both phases
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def dottedMap (A : Module.End ℂ WeylPair) : Module.End ℂ WeylPair where
  toFun z := conj (A (conj z))
  map_add' u z := by simp
  map_smul' c z := by
    have e : conj (c • z) = conj c • conj z := by ext i; simp
    rw [e,map_smul]
    ext i
    simp

theorem dottedMap_smul (c : ℂ) (A : Module.End ℂ WeylPair) :
    dottedMap (c • A) = conj c • dottedMap A := by
  ext z i
  simp [dottedMap]

theorem dottedMap_add_one (A : Module.End ℂ WeylPair) (z : WeylPair) :
    dottedMap (1 + A) z = z + dottedMap A z := by
  simp [dottedMap]

theorem dottedMap_square {A : Module.End ℂ WeylPair} (a : ∀ v, A (A v) = 0)
    (z : WeylPair) : dottedMap A (dottedMap A z) = 0 := by
  simp [dottedMap,a]

def unitSpin (M : Module.End ℂ WeylPair) : Prop :=
  M (spinUnit 0) 0 * M (spinUnit 1) 1 - M (spinUnit 1) 0 * M (spinUnit 0) 1 = 1

theorem shear_unit (t : ℂ) (k : Momentum) (w : WeylPair) :
    unitSpin (1 + t • shear k w) := by
  simp only [unitSpin,LinearMap.add_apply,Module.End.one_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  generalize e : momentumPair k = M
  simp only [shear,nullRow,LinearMap.coe_mk,AddHom.coe_mk,e,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,spinUnit,Pi.single_apply]
  norm_num
  ring

theorem shear_stable {k : Momentum} (hk : massPolynomial k = 0)
    (t : ℂ) (w u z : WeylPair) :
    momentumPair k ((1 + t • shear k w : Module.End ℂ WeylPair) u)
      (dottedMap (1 + t • shear k w) z) = momentumPair k u z := by
  have e : momentumPair k u (dottedMap (shear k w) z) = 0 := by
    have q := congrArg conj (shear_kernel hk w (conj z) (conj u))
    rw [momentumPair_conj,starRingEnd_self_apply,map_zero] at q
    exact q
  simp only [LinearMap.add_apply,Module.End.one_apply,LinearMap.smul_apply,dottedMap_add_one,
    dottedMap_smul,map_add,map_smul,shear_kernel hk,e,smul_zero,add_zero]

theorem shear_dotted (k : Momentum) (w z : WeylPair) :
    dottedMap (shear k w) z =
      momentumPair k (conj w) z • conj (nullRow k w) := by
  change conj (momentumPair k (conj z) w • nullRow k w) = _
  have h (c : ℂ) (v : WeylPair) : conj (c • v) = conj c • conj v := by ext i; simp
  rw [h,momentumPair_conj,starRingEnd_self_apply]

#print axioms XuGap.dottedMap_smul
#print axioms XuGap.dottedMap_add_one
#print axioms XuGap.dottedMap_square
#print axioms XuGap.shear_unit
#print axioms XuGap.shear_stable
#print axioms XuGap.shear_dotted

end XuGap
