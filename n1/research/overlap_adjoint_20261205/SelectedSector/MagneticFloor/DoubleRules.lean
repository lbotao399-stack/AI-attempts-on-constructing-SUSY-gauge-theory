import SelectedSector.DoubleLinear
import SelectedSector.ParityExtend

/-! The two odd embeddings use the same parity matrix. The extra
factor on the reflected copy cancels the phase in the graded square. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open scoped Matrix Matrix.L2OpNorm Kronecker
open Matrix
variable {Y σ : Type} [TopologicalSpace Y] [CompactSpace Y] [Fintype σ] [DecidableEq σ]
variable (d : HalfMatrix Y σ)

omit [CompactSpace Y] in
theorem left_formula (p : Bool) (x : HalfMatrix Y σ) :
    evenOddLeft d p x =
      if p then (-Complex.I) • doublePlane (x*d) 1 else doublePlane x 1 := by
  cases p <;> rfl

omit [Fintype σ] [CompactSpace Y] in
theorem right_formula (p : Bool) (x : HalfMatrix Y σ) :
    evenOddRight d p x = if p then doublePlane d x else doublePlane 1 x := by
  cases p <;> rfl

omit [CompactSpace Y] in
theorem left_product (hd : d*d=1) (p q : Bool) (x : HalfMatrix Y σ) (_ : x ∈ stripe d p)
    (y : HalfMatrix Y σ) (hy : y ∈ stripe d q) :
    evenOddLeft d (xor p q) (x*y) = evenOddLeft d p x * evenOddLeft d q y := by
  change d*y = if q then -(y*d) else y*d at hy
  cases p <;> cases q
  · simp [left_formula,double_mul]
  · simp [left_formula,mul_smul_comm,double_mul,mul_assoc]
  · change d*y = y*d at hy
    simp [left_formula,smul_mul_assoc,double_mul,mul_assoc,hy]
  · change d*y = -(y*d) at hy
    have h : x*d*(y*d) = -(x*y) := by
      rw [←mul_assoc,mul_assoc x d y,hy]
      erw [_root_.mul_neg x (y*d),_root_.neg_mul (x*(y*d)) d]
      rw [←mul_assoc x y d,mul_assoc,hd,mul_one]
    change doublePlane (x*y) 1 =
      ((-Complex.I) • doublePlane (x*d) 1) * ((-Complex.I) • doublePlane (y*d) 1)
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,_root_.neg_mul_neg,Complex.I_mul_I,
      double_mul,one_mul,h,double_negative]
    erw [neg_one_smul ℂ (-doublePlane (x*y) 1),neg_neg]

omit [CompactSpace Y] in
theorem right_product (hd : d*d=1) (p q : Bool) (x : HalfMatrix Y σ) (_ : x ∈ stripe d p)
    (y : HalfMatrix Y σ) (_ : y ∈ stripe d q) :
    evenOddRight d (xor p q) (x*y) = evenOddRight d p x * evenOddRight d q y := by
  cases p <;> cases q <;> simp [right_formula,double_mul,hd]

#print axioms XuGap.SelectedSector.left_formula
#print axioms XuGap.SelectedSector.right_formula
#print axioms XuGap.SelectedSector.left_product
#print axioms XuGap.SelectedSector.right_product
end XuGap.SelectedSector
