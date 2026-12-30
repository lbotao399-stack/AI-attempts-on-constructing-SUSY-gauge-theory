import SelectedSector.DoublePlane

/-! The reflected tensor products are real-bilinear. Left and
right here are the first and second tensor slots. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open scoped Matrix Matrix.L2OpNorm Kronecker
open Matrix
variable {Y σ : Type} [TopologicalSpace Y] [CompactSpace Y] [Fintype σ] [DecidableEq σ]

def doubleLeft (b : HalfMatrix Y σ) : HalfMatrix Y σ →ₗ[ℝ] BothMatrix Y σ where
  toFun a := doublePlane a b
  map_add' := by
    intro x y
    apply ContinuousMap.ext
    rintro ⟨v,w⟩
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [double_matrix,ContinuousMap.add_apply,Matrix.add_apply,map_add,add_mul]
  map_smul' := by
    intro t x
    apply ContinuousMap.ext
    rintro ⟨v,w⟩
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [RingHom.id_apply,double_matrix,ContinuousMap.smul_apply,Matrix.smul_apply,
      Complex.real_smul,map_mul,Complex.conj_ofReal,mul_assoc]

def doubleRight (a : HalfMatrix Y σ) : HalfMatrix Y σ →ₗ[ℝ] BothMatrix Y σ where
  toFun b := doublePlane a b
  map_add' := by
    intro x y
    apply ContinuousMap.ext
    rintro ⟨v,w⟩
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [double_matrix,ContinuousMap.add_apply,Matrix.add_apply,mul_add]
  map_smul' := by
    intro t x
    apply ContinuousMap.ext
    rintro ⟨v,w⟩
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [RingHom.id_apply,double_matrix,ContinuousMap.smul_apply,Matrix.smul_apply,mul_smul_comm]

omit [Fintype σ] [DecidableEq σ] [CompactSpace Y] in
theorem double_negative (a b : HalfMatrix Y σ) : doublePlane (-a) b = -doublePlane a b :=
  map_neg (doubleLeft b) a

def evenOddLeft (d : HalfMatrix Y σ) (p : Bool) : HalfMatrix Y σ →ₗ[ℝ] BothMatrix Y σ :=
  if p then (-Complex.I) • ((doubleLeft 1).comp (LinearMap.mulRight ℝ d))
  else doubleLeft 1

def evenOddRight (d : HalfMatrix Y σ) (p : Bool) : HalfMatrix Y σ →ₗ[ℝ] BothMatrix Y σ :=
  if p then doubleRight d else doubleRight 1

#print axioms XuGap.SelectedSector.doubleLeft
#print axioms XuGap.SelectedSector.doubleRight
#print axioms XuGap.SelectedSector.double_negative
#print axioms XuGap.SelectedSector.evenOddLeft
#print axioms XuGap.SelectedSector.evenOddRight
end XuGap.SelectedSector
