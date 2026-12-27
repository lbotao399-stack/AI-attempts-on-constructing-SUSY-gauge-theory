import XuGap.HookTransfer

/-!
# Polarizing derivatives of real null translations
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def spinColumn (M : Fin 2 → V) : WeylPair →ₗ[ℂ] V where
  toFun z := spinEval z M
  map_add' z w := by simp only [spinEval,Pi.add_apply,add_smul]; abel
  map_smul' c z := by
    simp only [spinEval,Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

def spinUnit (i : Fin 2) : WeylPair := Pi.single i 1

theorem spinColumn_unit (M : Fin 2 → V) (i : Fin 2) :
    spinColumn M (spinUnit i) = M i := by
  fin_cases i <;> simp [spinColumn,spinEval,spinUnit,Pi.single_apply]

theorem spinBilinear_ext (A B : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] W)
    (h : ∀ u : WeylPair, A u (conj u) = B u (conj u)) (u z : WeylPair) :
    A u z = B u z := by
  have r := h (u + conj z)
  have s := h (u + Complex.I • conj z)
  have t := h (conj z)
  have c : conj (Complex.I • conj z) = -Complex.I • z := by
    ext i
    simp
  simp only [map_add,c,starRingEnd_self_apply,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply] at r s t
  have a := h u
  simp only [smul_add,smul_neg,smul_smul,neg_mul,Complex.I_mul_I,neg_smul,one_smul,neg_neg] at s
  have e : A u z - B u z + (A (conj z) (conj u) - B (conj z) (conj u)) = 0 := by
    linear_combination (norm := module) r - a - t
  have f : Complex.I • (A u z - B u z - (A (conj z) (conj u) - B (conj z) (conj u))) = 0 := by
    linear_combination (norm := module) a + t - s
  have g := (smul_eq_zero.mp f).resolve_left Complex.I_ne_zero
  linear_combination (norm := module) (1/2:ℂ) • e + (1/2:ℂ) • g

def HookFrame.direction (F : HookFrame V) (v : V) :
    WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] V :=
  spinColumn (fun i => spinColumn (fun j => F.d i j v))

theorem HookFrame.direction_unit (F : HookFrame V) (v : V) (i : Fin 2) (z : WeylPair) :
    F.direction v (spinUnit i) z = F.p i z v := by
  rw [HookFrame.direction,spinColumn_unit]
  simp [HookFrame.p,spinColumn,spinEval]

#print axioms XuGap.spinColumn_unit
#print axioms XuGap.spinBilinear_ext
#print axioms XuGap.HookFrame.direction_unit

end XuGap
