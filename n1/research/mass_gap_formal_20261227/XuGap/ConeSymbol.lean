import XuGap.ConeShear

/-!
# Kernels of the two Pauli rows at a null momentum
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def momentumPair (k : Momentum) : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (spinSymbol k)
    (fun u v z => by simp only [spinSymbol,Pi.add_apply]; ring)
    (fun c u z => by simp only [spinSymbol,Pi.smul_apply,smul_eq_mul]; ring)
    (fun u z w => by simp only [spinSymbol,Pi.add_apply]; ring)
    (fun c u z => by simp only [spinSymbol,Pi.smul_apply,smul_eq_mul]; ring)

theorem momentumPair_apply (k : Momentum) (u z : WeylPair) :
    momentumPair k u z = spinSymbol k u z := rfl

theorem momentumPair_ext {k q : Momentum}
    (a : ∀ u z, momentumPair k u z = momentumPair q u z) : k = q := by
  by_contra ne
  obtain ⟨w,hw,_⟩ := pole_exists (sub_ne_zero.mpr ne)
  apply hw
  rw [inner_sub_left,sub_eq_zero]
  apply Complex.ofReal_injective
  rw [spinRay_pair,spinRay_pair]
  exact a _ _

theorem momentumPair_conj (k : Momentum) (u z : WeylPair) :
    conj (momentumPair k u z) = momentumPair k (conj z) (conj u) := by
  simp [momentumPair_apply,spinSymbol]
  ring

def nullRow (k : Momentum) (w : WeylPair) : WeylPair :=
  ![-momentumPair k (spinUnit 1) w, momentumPair k (spinUnit 0) w]

theorem nullRow_pair (k : Momentum) (w z : WeylPair) :
    momentumPair k (nullRow k w) z =
      (massPolynomial k : ℂ) * (w 0 * z 1 - w 1 * z 0) := by
  simp [nullRow,momentumPair_apply,spinSymbol,spinUnit,Pi.single_apply,massPolynomial]
  ring_nf
  simp [Complex.I_sq]
  ring

def shear (k : Momentum) (w : WeylPair) : Module.End ℂ WeylPair where
  toFun u := momentumPair k u w • nullRow k w
  map_add' u v := by rw [map_add,LinearMap.add_apply,add_smul]
  map_smul' c u := by rw [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_smul]; rfl

theorem shear_twice (k : Momentum) (w u : WeylPair) :
    shear k w (shear k w u) = 0 := by
  change momentumPair k (momentumPair k u w • nullRow k w) w • nullRow k w = 0
  rw [map_smul,LinearMap.smul_apply,nullRow_pair,mul_comm (w 1) (w 0),sub_self,mul_zero,smul_zero,zero_smul]

theorem shear_kernel {k : Momentum} (hk : massPolynomial k = 0) (w u z : WeylPair) :
    momentumPair k (shear k w u) z = 0 := by
  change momentumPair k (momentumPair k u w • nullRow k w) z = 0
  rw [map_smul,LinearMap.smul_apply,nullRow_pair,hk,Complex.ofReal_zero,zero_mul,smul_zero]

#print axioms XuGap.momentumPair_apply
#print axioms XuGap.momentumPair_ext
#print axioms XuGap.momentumPair_conj
#print axioms XuGap.nullRow_pair
#print axioms XuGap.shear_twice
#print axioms XuGap.shear_kernel

end XuGap
