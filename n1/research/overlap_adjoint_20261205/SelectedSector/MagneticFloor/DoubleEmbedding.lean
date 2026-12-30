import SelectedSector.DoubleRules
import SelectedSector.GradedPlane

/-! Build both half-algebra maps and compute their graded square
as the ordinary reflected tensor product. -/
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
theorem double_cross (p q : Bool) (x y : HalfMatrix Y σ) (hy : y ∈ stripe d q) :
    evenOddRight d p x * evenOddLeft d q y =
      if p && q then -(evenOddLeft d q y * evenOddRight d p x)
      else evenOddLeft d q y * evenOddRight d p x := by
  change d*y = if q then -(y*d) else y*d at hy
  have e : d*(y*d) = (if q then -(y*d) else y*d)*d := by rw [←mul_assoc,hy]
  cases p <;> cases q <;>
    simp [right_formula,left_formula,smul_mul_assoc,mul_smul_comm,double_mul,e,hy,
      _root_.neg_mul,double_negative]
  erw [_root_.neg_mul (y*d) d,double_negative,smul_neg]

def doubleEmbedding (hd : d*d = 1) : GradedPlane (HalfMatrix Y σ) (BothMatrix Y σ) where
  degree := stripe d
  unity := stripe_one d
  product := stripe_product d
  left := stripeHom d (evenOddLeft d) hd double_unit (left_product d hd)
  right := stripeHom d (evenOddRight d) hd double_unit (right_product d hd)
  cross := by
    intro p q x y hx hy
    change stripeLift d (evenOddRight d) x * stripeLift d (evenOddLeft d) y =
      if p && q then -(stripeLift d (evenOddLeft d) y * stripeLift d (evenOddRight d) x)
      else stripeLift d (evenOddLeft d) y * stripeLift d (evenOddRight d) x
    rw [stripe_lift d _ hd hx,stripe_lift d _ hd hy]
    exact double_cross d p q x y hy

theorem double_square (hd : d*d = 1) {p : Bool} {x : HalfMatrix Y σ} (hx : x ∈ stripe d p) :
    (doubleEmbedding d hd).square p x = doublePlane x x := by
  have l : (doubleEmbedding d hd).left x = evenOddLeft d p x := stripe_lift d _ hd hx
  have r : (doubleEmbedding d hd).right x = evenOddRight d p x := stripe_lift d _ hd hx
  rw [GradedPlane.square,l,r]
  cases p <;> simp [left_formula,right_formula,smul_mul_assoc,double_mul,
    mul_assoc,hd,smul_smul,Complex.I_mul_I]

#print axioms XuGap.SelectedSector.double_cross
#print axioms XuGap.SelectedSector.doubleEmbedding
#print axioms XuGap.SelectedSector.double_square
end XuGap.SelectedSector
